import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

open Filter Set MeasureTheory Real
open scoped Topology ENNReal

namespace Research.InverseMoments
noncomputable section

/-- The positive part makes this a nonnegative function on the whole real line. -/
def Y (x : ℝ) := max x⁻¹ 0

def tail (μ : Measure ℝ) (t : ℝ) := μ.real {x | t < Y x}

private theorem yMeas : Measurable Y := measurable_id.inv.max measurable_const

private theorem tailMeas (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (tail μ) := by
  apply Antitone.measurable
  intro a b hab
  exact measureReal_mono (fun x hx => lt_of_le_of_lt hab hx)

private theorem level {t : ℝ} (ht : 0 < t) : {x | t < Y x} = Ioo 0 t⁻¹ := by
  ext x
  change t < max x⁻¹ 0 ↔ 0 < x ∧ x < t⁻¹
  rw [lt_max_iff]
  constructor
  · rintro (h|h)
    · have hx : 0 < x := inv_pos.mp (ht.trans h)
      exact ⟨hx, (lt_inv_comm₀ hx ht).2 (by simpa using h)⟩
    · linarith
  · rintro ⟨hx,h⟩
    left
    exact (lt_inv_comm₀ ht hx).2 h

private theorem tail_tendsto {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    [NoAtoms (μ : Measure ℝ)] (hweak : Tendsto μs atTop (𝓝 μ)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => tail (μs n) t) atTop (𝓝 (tail μ t)) := by
  have hnull : (μ : Measure ℝ) (frontier (Ioo 0 t⁻¹)) = 0 := by
    rw [frontier_Ioo (inv_pos.mpr ht)]
    exact (Set.finite_singleton (t⁻¹)).insert 0 |>.measure_zero _
  simpa only [tail, level ht, measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull)

def weightedTail (μ : Measure ℝ) (q t : ℝ) := tail μ t * t ^ (q-1)

private theorem tail_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ tail μ t := ENNReal.toReal_nonneg
private theorem weight_nonneg (μ : Measure ℝ) (q : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ weightedTail μ q t := mul_nonneg (tail_nonneg _ _) (Real.rpow_nonneg ht.le _)

private theorem weight_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ) :
    Measurable (weightedTail μ q) :=
  (tailMeas μ).mul (measurable_id.pow_const _)

private theorem layer (μ : Measure ℝ) [IsFiniteMeasure μ] {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ENNReal.ofReal (Y x ^ q) ∂μ) =
    ENNReal.ofReal q * ∫⁻ t in Ioi 0, ENNReal.ofReal (weightedTail μ q t) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul (f := Y) μ (ae_of_all _ (fun x => le_max_right _ _))
        yMeas.aemeasurable hq]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [weightedTail, ENNReal.ofReal_mul (tail_nonneg _ _), tail, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem integral_layer (μ : Measure ℝ) [IsFiniteMeasure μ] {q : ℝ} (hq : 0 < q)
    (h : IntegrableOn (weightedTail μ q) (Ioi 0)) :
    Integrable (fun x => Y x ^ q) μ ∧
    (∫ x, Y x ^ q ∂μ) = q * ∫ t in Ioi 0, weightedTail μ q t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedTail μ q :=
    by filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
       exact weight_nonneg μ q ht
  have hn' : 0 ≤ᵐ[μ] fun x => Y x ^ q :=
    ae_of_all _ (fun x => Real.rpow_nonneg (le_max_right _ _) _)
  have he := layer μ hq
  rw [← ofReal_integral_eq_lintegral_ofReal h hn, ← ENNReal.ofReal_mul hq.le] at he
  have hi : Integrable (fun x => Y x ^ q) μ :=
    ⟨(yMeas.pow_const q).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn').2
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn'] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn')
    (mul_nonneg hq.le (integral_nonneg_of_ae hn))).mp he

/-- Weak convergence and a uniform Gaussian upper bound for the reciprocal's
tail imply convergence of every positive reciprocal moment. No limiting moment
or uniform integrability is assumed. -/
theorem inverse_moment_convergence {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    [NoAtoms (μ : Measure ℝ)] (hweak : Tendsto μs atTop (𝓝 μ))
    {C b q : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hpos : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), 0 < x)
    (hposLim : ∀ᵐ x ∂(μ : Measure ℝ), 0 < x)
    (hsmall : ∀ n t, 0 < t → (μs n : Measure ℝ).real (Ioo 0 t⁻¹) ≤ C * exp (-b*t^2)) :
    Integrable (fun x : ℝ => x ^ (-q)) (μ : Measure ℝ) ∧
    Tendsto (fun n => ∫ x : ℝ, x ^ (-q) ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ (-q) ∂(μ : Measure ℝ))) := by
  let bound : ℝ → ℝ := fun t => C * (t^(q-1) * exp (-b*t^2))
  have hbInt : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith : -1 < q-1)).const_mul C
  have hbd (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖weightedTail (μs n) q t‖ ≤ bound t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ ht')]
    have hh := mul_le_mul_of_nonneg_right (hsmall n t ht') (Real.rpow_nonneg ht'.le (q-1))
    simpa only [weightedTail, tail, level ht', bound, mul_assoc, mul_left_comm, mul_comm] using hh
  have hpt (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => weightedTail (μs n) q t) atTop (𝓝 (weightedTail μ q t)) :=
    (tail_tendsto hweak ht).mul_const _
  have hbdLim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖weightedTail μ q t‖ ≤ bound t := by
    filter_upwards [ae_all_iff.mpr hbd,
      self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht hp
    exact le_of_tendsto (hpt t hp).norm (Eventually.of_forall ht)
  have conv := tendsto_integral_of_dominated_convergence bound
    (fun n => (weight_meas (μs n) q).aestronglyMeasurable) hbInt hbd
    (by filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
        exact hpt t ht)
  have il (ν : ProbabilityMeasure ℝ) (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 < x)
      (hdom : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖weightedTail ν q t‖ ≤ bound t) :
      Integrable (fun x : ℝ => x ^ (-q)) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ (-q) ∂(ν : Measure ℝ)) = q * ∫ t in Ioi 0, weightedTail ν q t := by
    have hmatch : (fun x : ℝ => x ^ (-q)) =ᵐ[(ν : Measure ℝ)] (fun x => Y x ^ q) := by
      filter_upwards [hν] with x hx
      simp [Y, max_eq_left (inv_nonneg.mpr hx.le), Real.rpow_neg hx.le, Real.inv_rpow hx.le]
    have h := integral_layer (ν : Measure ℝ) hq
      (hbInt.mono' (weight_meas ν q).aestronglyMeasurable hdom)
    exact ⟨h.1.congr hmatch.symm, (integral_congr_ae hmatch).trans h.2⟩
  refine ⟨(il μ hposLim hbdLim).1, ?_⟩
  simp_rw [(fun n => (il (μs n) (hpos n) (hbd n)).2), (il μ hposLim hbdLim).2]
  exact conv.const_mul q

end
end Research.InverseMoments
