import ExtensionRandomContour
import ExtensionRandomSmallBall

/-! Subcritical inverse moments for the weighted depth on the actual
uniformly marked Catalan sample space. -/
namespace Research.MultiMarked
open Research.Catalan Research.LeafContour MeasureTheory Finset
open scoped Topology
noncomputable section
open Classical

private theorem selected_sum (p : Painted) :
    (∑ i : Leaf p.tree, if p.flags i then 1 else 0) = p.selected := by
  induction p with
  | leaf b => cases b <;> simp [Painted.flags,Painted.tree,Painted.selected,Leaf]
  | branch a b ia ib =>
    simp only [Painted.flags,Painted.tree,Painted.selected,Leaf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ia,ib]

def markedDepth (p : Painted) : ℕ :=
  ∑ i : Leaf p.tree, if p.flags i then LeafContour.depth p.tree i else 0

theorem union_le_marked_depth (p : Painted) : p.unionSize ≤ markedDepth p := by
  induction p with
  | leaf b => cases b <;> simp [Painted.unionSize,markedDepth,Painted.flags,Painted.tree,LeafContour.depth,Leaf]
  | branch a b ia ib =>
    have h (p : Painted) :
        (∑ i : Leaf p.tree, if p.flags i then LeafContour.depth p.tree i + 1 else 0) =
        markedDepth p + p.selected := by
      rw [markedDepth,←selected_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp_all
    simp only [markedDepth,Painted.tree,Leaf,Fintype.sum_sum_type,Painted.flags,LeafContour.depth,
      Sum.elim_inl,Sum.elim_inr,Painted.unionSize,h]
    unfold markedDepth at ia ib
    split <;> split <;> omega

/-- The usual weighted sum of the original tree's leaf depths. Its weights
can depend on this tree and the marked positions. -/
def weightedDepth (p : Painted) (w : Leaf p.tree → ℝ) : ℝ :=
  ∑ i, w i*(LeafContour.depth p.tree i:ℝ)

theorem weighted_lower (p : Painted) (w : Leaf p.tree → ℝ) (c : ℝ) (hc : 0≤c)
    (hw : ∀ i, 0≤w i) (hm : ∀ i, p.flags i=true → c≤w i) :
    c*p.unionSize ≤ weightedDepth p w := by
  have h := mul_le_mul_of_nonneg_left (show (p.unionSize:ℝ) ≤ markedDepth p by exact_mod_cast union_le_marked_depth p) hc
  refine h.trans ?_
  rw [markedDepth,Nat.cast_sum,mul_sum,weightedDepth]
  apply sum_le_sum
  intro i _
  cases he : p.flags i with
  | false => simp [he, mul_nonneg (hw i)]
  | true => simpa [he] using mul_le_mul_of_nonneg_right (hm i he) (Nat.cast_nonneg (LeafContour.depth p.tree i))

/-- All distributions of nonnegative weights on a given marked sample
which give each of its k+1 marked leaves at least c have the same uniform
upper bound, independently of how weights vary with shape or labels. The
tree and the marked subset together are distributed uniformly. -/
theorem weighted_subcritical (k : ℕ) (q c : ℝ) (hq : 0<q) (hqk : q<(2*k+2:ℕ)) (hc : 0<c) :
    ∃ B : ℝ, ∀ (u : ℕ) (_ : k+1≤u)
      (w : (p : SampleSpace k u) → Leaf p.val.tree → ℝ)
      (_ : ∀ p i, 0≤w p i) (_ : ∀ p i, p.val.flags i=true → c≤w p i),
      (∫ p : SampleSpace k u,
        (weightedDepth p.val (w p)/Real.sqrt (k+1+u:ℕ))^(-q) ∂(uniform k u : Measure _)) ≤ B := by
  obtain ⟨M,hM⟩ := subcritical_inverse_moments k q hq hqk
  refine ⟨c^(-q)*M,?_⟩
  intro u hu w hw hwm
  obtain ⟨hi,hint⟩ := hM u hu
  let U := (uniform k u : Measure (SampleSpace k u))
  let f := fun (x : ℝ) => x^(-q)
  have hmf : Measurable f := measurable_id.pow_const _
  have hm : Measurable (normalized (k:=k) (u:=u)) := measurable_of_finite _
  have hi' : Integrable (fun p : SampleSpace k u => f (normalized p)) U := by
    rw [unionLaw,ProbabilityMeasure.toMeasure_map] at hi
    exact (integrable_map_measure hmf.aestronglyMeasurable hm.aemeasurable).1 hi
  have hint' : (∫ p : SampleSpace k u, f (normalized p) ∂U) ≤ M := by
    rw [unionLaw,ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable hmf.aestronglyMeasurable] at hint
    exact hint
  have hpos : ∀ᵐ p ∂U, 0<normalized p := by
    have hp := unionLaw_positive k u (by omega)
    rw [unionLaw,ProbabilityMeasure.toMeasure_map] at hp
    exact (ae_map_iff hm.aemeasurable measurableSet_Ioi).1 hp
  let g := fun p : SampleSpace k u => weightedDepth p.val (w p)/Real.sqrt (k+1+u:ℕ)
  have hbound : ∀ᵐ p ∂U, g p^(-q) ≤ c^(-q)*f (normalized p) := by
    filter_upwards [hpos] with p hp
    have hh : c*normalized p ≤ g p := by
      rw [normalized,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (weighted_lower _ _ c hc.le (hw p) (hwm p)) (Real.sqrt_nonneg _)
    simpa [f,Real.mul_rpow hc.le hp.le] using Real.rpow_le_rpow_of_nonpos (mul_pos hc hp) hh (neg_nonpos.mpr hq.le)
  have hr := hi'.const_mul (c^(-q))
  have hgi : Integrable (fun p => g p^(-q)) U := by
    apply hr.mono' (measurable_of_finite _).aestronglyMeasurable
    filter_upwards [hbound] with p hh
    have hg : 0≤g p := div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw p i) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hg (-q))] using hh
  calc
    _ ≤ ∫ p, c^(-q)*f (normalized p) ∂U := integral_mono_ae hgi hr hbound
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint' (Real.rpow_nonneg hc.le _)

end
end Research.MultiMarked
