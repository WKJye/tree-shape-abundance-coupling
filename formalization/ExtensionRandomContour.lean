import ExtensionRandomMultiMarked
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The deterministic contour clock underlying joint convergence of the
depths of sampled leaves. Leaf ranks below start at zero. -/
namespace Research.LeafContour
open Research.Catalan Research.MultiMarked Filter Set
open scoped Topology
noncomputable section

def height : Tree → ℕ
  | .leaf => 0
  | .branch a b => max (height a) (height b) + 1

def rank : (t : Tree) → Leaf t → ℕ
  | .leaf, _ => 0
  | .branch a b, i => Sum.elim (rank a) (fun j => a.leaves + rank b j) i

def depth : (t : Tree) → Leaf t → ℕ
  | .leaf, _ => 0
  | .branch a b, i => Sum.elim (fun j => depth a j+1) (fun j => depth b j+1) i

private theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t <;> simp_all [Tree.leaves]

theorem rank_lt (t : Tree) (i : Leaf t) : rank t i < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | branch a b ia ib =>
    rcases i with j|j
    · exact (ia j).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (ib j) _

theorem depth_le_height (t : Tree) (i : Leaf t) : depth t i ≤ height t := by
  induction t with
  | leaf => rfl
  | branch a b ia ib =>
    rcases i with j|j
    · exact Nat.succ_le_succ ((ia j).trans (le_max_left ..))
    · exact Nat.succ_le_succ ((ib j).trans (le_max_right ..))

/-- The values at times 0,...,4(n-1) of the clockwise contour walk.
The three zeros in a branch are the visits to its root. -/
def tour : Tree → List ℕ
  | .leaf => [0]
  | .branch a b => 0 :: (tour a).map Nat.succ ++ [0] ++ (tour b).map Nat.succ ++ [0]

theorem tour_length (t : Tree) : (tour t).length + 3 = 4*t.leaves := by
  induction t with
  | leaf => rfl
  | branch a b ia ib => simp [tour,Tree.leaves]; omega

/-- Arrival from the parent costs one step on the left. The right subtree
starts after finishing the left tour and passing through the root. -/
def visit : (t : Tree) → Leaf t → ℕ
  | .leaf, _ => 0
  | .branch a b, i => Sum.elim (fun j => 1+visit a j)
      (fun j => (tour a).length+2+visit b j) i

theorem visit_lt (t : Tree) (i : Leaf t) : visit t i < (tour t).length := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | branch a b ia ib =>
    rcases i with j|j
    · have h := ia j
      simp [tour,visit]; omega
    · have h := ib j
      simp [tour,visit]; omega

theorem tour_at_visit (t : Tree) (i : Leaf t) : (tour t)[visit t i]? = some (depth t i) := by
  induction t with
  | leaf => rfl
  | branch a b ia ib =>
    rcases i with j|j
    · have hj := visit_lt a j
      simpa [tour, visit, depth, Nat.one_add, List.getElem?_append, hj] using ia j
    · have hj := visit_lt b j
      have hh := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (ib j))
      simp only [tour,visit,depth,Sum.elim_inr,List.map_cons,List.cons_append,List.append_assoc,
        List.nil_append]
      rw [show (tour a).length+2+visit b j = ((tour a).length+(visit b j+1))+1 by omega]
      simp [List.getElem?_append,hj,hh]

/-- A uniform bound for every leaf of every tree, before any randomness.
At a left step the signed clock error grows by one, at a right step it
decreases by one. -/
theorem visit_rank_bound (t : Tree) (i : Leaf t) :
    |(visit t i : ℝ)-4*(rank t i:ℝ)| ≤ depth t i := by
  induction t with
  | leaf => simp [visit,rank,depth]
  | branch a b il ir =>
    have len : ((tour a).length : ℝ)+3 = 4*(a.leaves:ℝ) := by exact_mod_cast tour_length a
    rcases i with j|j
    · have h := abs_le.mp (il j)
      simp only [visit,rank,depth,Sum.elim_inl,Nat.cast_add,Nat.cast_one]
      rw [abs_le]
      constructor <;> linarith [h.1,h.2]
    · have h := abs_le.mp (ir j)
      simp only [visit,rank,depth,Sum.elim_inr,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      rw [abs_le]
      constructor <;> linarith [h.1,h.2]

/-- The leaf-ordered interpolation in the manuscript uses the right
endpoints (rank+1)/n. The contour time uses the true 4(n-1) traversal. -/
theorem normalized_clock (t : Tree) (hn : 2 ≤ t.leaves) (i : Leaf t) :
    |(visit t i:ℝ)/(4*((t.leaves:ℝ)-1)) - ((rank t i:ℝ)+1)/(t.leaves:ℝ)| ≤
      ((height t:ℝ)+4)/(4*((t.leaves:ℝ)-1)) := by
  let n : ℝ := t.leaves
  let r : ℝ := rank t i
  let v : ℝ := visit t i
  have n2 : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have np : 0<n := by linarith
  have dn : 0<4*(n-1) := by linarith
  have rr : r+1≤n := by dsimp [r,n]; exact_mod_cast (show rank t i + 1 ≤ t.leaves from rank_lt t i)
  have rp : 0≤r := Nat.cast_nonneg _
  have he : |v-4*r| ≤ (height t:ℝ) :=
    (visit_rank_bound t i).trans (by exact_mod_cast depth_le_height t i)
  have he' := abs_le.mp he
  change |v/(4*(n-1))-(r+1)/n| ≤ ((height t:ℝ)+4)/(4*(n-1))
  have rat : 0≤(r+1)/n := div_nonneg (by linarith) np.le
  have rat' : (r+1)/n ≤ 1 := (div_le_one np).2 rr
  rw [show v/(4*(n-1))-(r+1)/n = ((v-4*r)-4+4*((r+1)/n))/(4*(n-1)) by
        field_simp; ring, abs_div, abs_of_pos dn,div_le_div_iff_of_pos_right dn,abs_le]
  constructor <;> linarith [he'.1,he'.2]

def duration (t : Tree) : ℝ := 4*((t.leaves:ℝ)-1)
def clock (t : Tree) (i : Leaf t) : ℝ := visit t i / duration t
def rankTime (t : Tree) (i : Leaf t) : ℝ := ((rank t i:ℝ)+1)/(t.leaves:ℝ)

/-- Piecewise constant normalized contour. At each lattice point it equals
the corresponding traversal height, including both endpoints. -/
def contour (t : Tree) (x : ℝ) : ℝ :=
  (((tour t)[⌊x*duration t⌋₊]?).getD 0 : ℕ) / Real.sqrt (t.leaves:ℝ)

private theorem duration_pos (t : Tree) (hn : 2≤t.leaves) : 0<duration t := by
  have h : (2:ℝ)≤t.leaves := by exact_mod_cast hn
  dsimp [duration]; linarith

theorem contour_at_clock (t : Tree) (hn : 2≤t.leaves) (i : Leaf t) :
    contour t (clock t i)= (depth t i:ℝ)/Real.sqrt (t.leaves:ℝ) := by
  simp [contour,clock,div_mul_cancel₀ _ (duration_pos t hn).ne',tour_at_visit]

private theorem clock_mem (t : Tree) (hn : 2≤t.leaves) (i : Leaf t) : clock t i ∈ Icc (0:ℝ) 1 := by
  have hv := visit_lt t i
  have he := tour_length t
  have h : visit t i + 4 ≤ 4*t.leaves := by omega
  have hr : (visit t i:ℝ) + 4 ≤ 4*(t.leaves:ℝ) := by exact_mod_cast h
  refine ⟨div_nonneg (Nat.cast_nonneg _) (duration_pos t hn).le,(div_le_one (duration_pos t hn)).2 ?_⟩
  dsimp [duration]; linarith

private theorem leaf_evaluation_aux {m : ℕ} (T : ℕ → Tree) (hn : ∀ n, 2≤(T n).leaves)
    (i : (n : ℕ) → Fin m → Leaf (T n)) (x : Fin m → ℝ) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 1)) (hx : ∀ a, x a ∈ Icc 0 1)
    (hcontour : TendstoUniformlyOn (fun n => contour (T n)) h atTop (Icc 0 1))
    (hclock : Tendsto (fun n => ((height (T n):ℝ)+4)/duration (T n)) atTop (𝓝 0))
    (hrank : Tendsto (fun n a => rankTime (T n) (i n a)) atTop (𝓝 x)) :
    Tendsto (fun n a => (depth (T n) (i n a):ℝ)/Real.sqrt ((T n).leaves:ℝ))
      atTop (𝓝 (fun a => h (x a))) := by
  apply tendsto_pi_nhds.mpr
  intro a
  have hr := tendsto_pi_nhds.mp hrank a
  have hd : Tendsto (fun n => dist (rankTime (T n) (i n a)) (clock (T n) (i n a))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => by
      rw [dist_comm,Real.dist_eq]
      exact normalized_clock (T n) (hn n) (i n a)) hclock
  have hc := hr.congr_dist hd
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall (fun n => clock_mem (T n) (hn n) (i n a))⟩
  simpa only [contour_at_clock _ (hn _) _] using hcontour.tendsto_comp (hh _ (hx a)) hw

private theorem height_attained (t : Tree) : ∃ i : Leaf t, depth t i = height t := by
  induction t with
  | leaf => exact ⟨(),rfl⟩
  | branch a b ia ib =>
    obtain ⟨i,hi⟩ := ia
    obtain ⟨j,hj⟩ := ib
    rcases le_total (height a) (height b) with hh | hh
    · exact ⟨.inr j,by simp [depth,height,hj,max_eq_right hh]⟩
    · exact ⟨.inl i,by simp [depth,height,hi,max_eq_left hh]⟩

private theorem clock_error_vanishes {T : ℕ → Tree} (hn : ∀ n, 2≤(T n).leaves)
    (hN : Tendsto (fun n => ((T n).leaves:ℝ)) atTop atTop)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1))
    (hc : TendstoUniformlyOn (fun n => contour (T n)) h atTop (Icc 0 1)) :
    Tendsto (fun n => ((height (T n):ℝ)+4)/duration (T n)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hh
  let N : ℕ → ℝ := fun n => (T n).leaves
  have hs : Tendsto (fun n => Real.sqrt (N n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def,N] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  have hsum : Tendsto (fun n => (B+1)/Real.sqrt (N n)+4/N n) atTop (𝓝 0) := by
    simpa using (hs.const_div_atTop (B+1)).add (hN.const_div_atTop 4)
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (by positivity) (duration_pos _ (hn n)).le)) _ hsum
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc 1 zero_lt_one] with n hclose
  obtain ⟨i,hi⟩ := height_attained (T n)
  let x := clock (T n) i
  have hx : x ∈ Icc (0:ℝ) 1 := clock_mem _ (hn n) i
  have hB' : h x ≤ B := hB ⟨x,hx,rfl⟩
  have he := hclose x hx
  change |h x - contour (T n) (clock (T n) i)| < 1 at he
  rw [contour_at_clock _ (hn n),hi] at he
  have bound : ((height (T n):ℝ))/Real.sqrt (N n) ≤ B+1 := by linarith [(abs_lt.mp he).1]
  have n2 : 2≤N n := by dsimp [N]; exact_mod_cast hn n
  have sn : 0<Real.sqrt (N n) := Real.sqrt_pos.2 (by linarith)
  have dur : N n ≤ duration (T n) := by change N n ≤ 4*(N n-1); linarith
  have sq := Real.mul_self_sqrt (n2.trans' (by norm_num) : (0:ℝ) ≤ N n)
  calc
    _ ≤ ((height (T n):ℝ)+4)/N n := div_le_div_of_nonneg_left (by positivity) (by linarith) dur
    _ = (((height (T n):ℝ))/Real.sqrt (N n))/Real.sqrt (N n)+4/N n := by rw [div_div, sq,add_div]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right bound sn.le) _

/-- Along a uniformly convergent sequence of real normalized contours, all
fixed marked leaf depths converge jointly, whenever their leaf ranks do.
Neither a height hypothesis nor an independent contour for each mark is
required. This also applies samplewise to a coupling of contour paths. -/
theorem joint_leaf_evaluation {m : ℕ} (T : ℕ → Tree) (hn : ∀ n, 2≤(T n).leaves)
    (hN : Tendsto (fun n => ((T n).leaves:ℝ)) atTop atTop)
    (i : (n : ℕ) → Fin m → Leaf (T n)) (x : Fin m → ℝ) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 1)) (hx : ∀ a, x a ∈ Icc 0 1)
    (hc : TendstoUniformlyOn (fun n => contour (T n)) h atTop (Icc 0 1))
    (hrank : Tendsto (fun n a => rankTime (T n) (i n a)) atTop (𝓝 x)) :
    Tendsto (fun n a => (depth (T n) (i n a):ℝ)/Real.sqrt ((T n).leaves:ℝ))
      atTop (𝓝 (fun a => h (x a))) :=
  leaf_evaluation_aux T hn i x h hh hx hc (clock_error_vanishes hn hN h hh hc) hrank

end
end Research.LeafContour
