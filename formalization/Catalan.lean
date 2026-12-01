import SackinWidth
import InverseMoments
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

open Filter Set MeasureTheory Finset Real
open scoped ENNReal Topology BigOperators
namespace Research.Catalan
noncomputable section

/-- Children are ordered; this is the full binary Catalan model. -/
inductive Tree where
  | leaf
  | branch (left right : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .branch l r => l.leaves + r.leaves

def Tree.depths : Tree → ℕ → List ℕ
  | .leaf, h => [h]
  | .branch l r, h => l.depths (h+1) ++ r.depths (h+1)

def Tree.internalDepths : Tree → ℕ → List ℕ
  | .leaf, _ => []
  | .branch l r, h => h :: (l.internalDepths (h+1) ++ r.internalDepths (h+1))

private theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t <;> simp_all [Tree.leaves]

@[simp] theorem depth_length (t : Tree) (h : ℕ) : (t.depths h).length = t.leaves := by
  induction t generalizing h <;> simp_all [Tree.depths, Tree.leaves]

private theorem depth_ge (t : Tree) (h k : ℕ) (hk : k ∈ t.depths h) : h ≤ k := by
  induction t generalizing h with
  | leaf => have : k = h := by simpa [Tree.depths] using hk
            omega
  | branch l r il ir =>
    simp only [Tree.depths, List.mem_append] at hk
    rcases hk with hh | hh
    · exact (Nat.le_succ h).trans (il _ hh)
    · exact (Nat.le_succ h).trans (ir _ hh)

private def bounded : ℕ → Finset Tree
  | 0 => {.leaf}
  | n+1 => insert .leaf (((bounded n) ×ˢ (bounded n)).image fun p => .branch p.1 p.2)

private theorem complete (n : ℕ) (t : Tree) (ht : t.leaves ≤ n) : t ∈ bounded n := by
  induction n generalizing t with
  | zero => have := leaves_pos t; omega
  | succ n ih =>
    cases t with
    | leaf => simp [bounded]
    | branch l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      change l.leaves + r.leaves ≤ _ at ht
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(l,r), Finset.mem_product.mpr ⟨ih l (by omega), ih r (by omega)⟩,rfl⟩

private def comb : ℕ → Tree
  | 0 => .leaf
  | n+1 => .branch .leaf (comb n)

private theorem leaves_comb (n : ℕ) : (comb n).leaves=n+1 := by
  induction n <;> simp_all [comb,Tree.leaves] <;> omega

/-- The zero index is a tree with two leaves. -/
def Samples (n : ℕ) := {t : Tree // t.leaves = n+2}
instance (n : ℕ) : Fintype (Samples n) := Fintype.subtype ((bounded (n+2)).filter (fun t => t.leaves=n+2))
  (by intro t; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨complete _ _ h.le, h⟩⟩)
instance (n : ℕ) : Nonempty (Samples n) := ⟨⟨comb (n+1),leaves_comb _⟩⟩
instance (n : ℕ) : MeasurableSpace (Samples n) := ⊤
instance (n : ℕ) : MeasurableSingletonClass (Samples n) := ⟨fun _ => trivial⟩
def uniform (n : ℕ) : ProbabilityMeasure (Samples n) := ⟨(PMF.uniformOfFintype (Samples n)).toMeasure, inferInstance⟩

def depth {n : ℕ} (t : Samples n) (i : Fin (n+2)) : ℕ :=
  (t.val.depths 0).get ⟨i.val,by simpa [t.property] using i.isLt⟩
theorem depth_pos {n : ℕ} (t : Samples n) (i : Fin (n+2)) : 0 < depth t i := by
  have hm : depth t i ∈ t.val.depths 0 := List.get_mem _ _
  rcases t with ⟨t,ht⟩
  cases t with
  | leaf => simp [Tree.leaves] at ht
  | branch l r =>
    simp only [Tree.depths, List.mem_append] at hm
    rcases hm with h|h
    · exact depth_ge _ _ _ h
    · exact depth_ge _ _ _ h

def leafCount {n : ℕ} (t : Samples n) (k : ℕ) := (univ.filter (fun i => depth t i=k)).card
def allDepths {n : ℕ} (t : Samples n) :=
  (List.ofFn (depth t) ++ t.val.internalDepths 0).toFinset
def width {n : ℕ} (t : Samples n) :=
  (allDepths t).sup (fun k => leafCount t k + (t.val.internalDepths 0).count k)
theorem leaves_at_level_le_width {n : ℕ} (t : Samples n) (k : ℕ) : leafCount t k ≤ width t := by
  by_cases h : ∃ i, depth t i=k
  · obtain ⟨i,hi⟩ := h
    have hk : k ∈ allDepths t := by
      simp only [allDepths,List.mem_toFinset,List.mem_append,List.mem_ofFn,Set.mem_range]
      exact Or.inl ⟨i,hi⟩
    exact (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun k => leafCount t k + (t.val.internalDepths 0).count k) hk)
  · have h' : ∀ i, depth t i ≠ k := by simpa only [not_exists] using h
    simp [leafCount,h']

def sackin {n : ℕ} (t : Samples n) := ∑ i, depth t i
def normS {n : ℕ} (t : Samples n) : ℝ :=
  (sackin t : ℝ) / ((n+2 : ℕ) * Real.sqrt (n+2 : ℕ))
private theorem normS_pos {n : ℕ} (t : Samples n) : 0 < normS t := by
  have h : 0 < sackin t := (depth_pos t (0 : Fin (n+2))).trans_le
    (single_le_sum (f:=depth t) (fun _ _ => Nat.zero_le _) (mem_univ _))
  unfold normS; positivity

def law (n : ℕ) : ProbabilityMeasure ℝ := (uniform n).map (measurable_of_finite (normS (n:=n))).aemeasurable

private theorem law_pos (n : ℕ) : ∀ᵐ x ∂(law n : Measure ℝ), 0 < x := by
  apply (ae_map_iff (measurable_of_finite (normS (n:=n))).aemeasurable measurableSet_Ioi).2
  exact ae_of_all _ (fun t => normS_pos t)

/-- The two imported probabilistic inputs are given their distributional meanings
on the actual uniform finite sample space: the weak limit of normalized Sackin
indices and the conditioned-tree width bound. No bound for an inverse moment
is a hypothesis. -/
theorem all_inverse_moments (A : ProbabilityMeasure ℝ) [NoAtoms (A : Measure ℝ)]
    (hA : ∀ᵐ x ∂(A : Measure ℝ), 0 < x) (weakLimit : Tendsto law atTop (𝓝 A))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (widthTail : ∀ n u, 0 < u →
      (uniform n : Measure (Samples n)).real {t | u ≤ (width t : ℝ)} ≤
        C * exp (-c*u^2 / (2*(n+2:ℕ)-1 : ℝ)))
    {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : ℝ => x ^ (-q)) (A : Measure ℝ) ∧
    Tendsto (fun n => ∫ x : ℝ, x ^ (-q) ∂(law n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ (-q) ∂(A : Measure ℝ))) := by
  apply InverseMoments.inverse_moment_convergence weakLimit (C:=C) (b:=c/8) (by positivity)
    hq law_pos hA
  intro n t ht
  let N : ℝ := (n+2 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hcut : 0 < t*Real.sqrt N/2 := by positivity
  rw [measureReal_def, show (law n : Measure ℝ) (Ioo 0 t⁻¹) =
      (uniform n : Measure (Samples n)) (normS ⁻¹' Ioo 0 t⁻¹) from
      (uniform n).map_apply' _ measurableSet_Ioo]
  change (uniform n : Measure (Samples n)).real _ ≤ _
  calc
    _ ≤ (uniform n : Measure (Samples n)).real {s | t*Real.sqrt N/2 ≤ (width s:ℝ)} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro s hs
      have hbound := SackinWidth.inverse_le_width (by omega : 0 < n+2)
        (depth s) (depth_pos s) (leaves_at_level_le_width s)
      have hleft : t < (normS s)⁻¹ := (lt_inv_comm₀ ht (normS_pos s)).2 hs.2
      rw [normS, inv_div] at hleft
      have hh : t < 2 * (width s:ℝ) / Real.sqrt N := hleft.trans_le hbound
      have hh' := (lt_div_iff₀ hr).mp hh
      change t * Real.sqrt N / 2 ≤ (width s : ℝ)
      linarith
    _ ≤ _ := widthTail n _ hcut
    _ ≤ C * exp (-(c/8)*t^2) := by
      gcongr C * exp ?_
      change -c * (t * Real.sqrt N / 2) ^ 2 / (2*N-1) ≤ _
      rw [div_le_iff₀ (by linarith : 0 < 2*N-1)]
      nlinarith [Real.sq_sqrt hN.le, mul_nonneg hc.le (sq_nonneg t),
        show c*t^2*(Real.sqrt N)^2 = c*t^2*N by rw [Real.sq_sqrt hN.le]]
end
end Research.Catalan
