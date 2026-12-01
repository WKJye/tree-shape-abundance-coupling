import ExtensionRandomWeighted

/-! Transfer from weak convergence to every subcritical inverse moment of
the actual weighted Catalan leaf-depth laws. The limit may have atoms. -/
namespace Research.MultiMarked
open Research.InverseMoments MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
open Classical

private theorem tail_level {t : ℝ} (ht : 0<t) :
    {x | t < Y x} = Ioo 0 t⁻¹ := by
  ext x
  change t < max x⁻¹ 0 ↔ 0<x ∧ x<t⁻¹
  rw [lt_max_iff]
  constructor
  · rintro (h|h)
    · have hx := inv_pos.mp (ht.trans h)
      exact ⟨hx,(lt_inv_comm₀ hx ht).2 (by simpa using h)⟩
    · linarith
  · rintro ⟨hx,hy⟩
    exact Or.inl ((lt_inv_comm₀ ht hx).2 hy)

private theorem weight_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ) :
    Measurable (weightedTail μ q) := by
  have ht : Antitone (tail μ) := fun _ _ hab => measureReal_mono (fun _ hx => lt_of_le_of_lt hab hx)
  exact ht.measurable.mul (measurable_id.pow_const _)

/-- A probability measure can have atoms at reciprocals of only countably
many positive thresholds, hence the layer-cake integral does not see them. -/
private theorem weak_layers {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto ν atTop (𝓝 μ)) (hpos : ∀ᵐ x ∂(μ:Measure ℝ), 0<x) (q : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => weightedTail (ν n) q t) atTop (𝓝 (weightedTail μ q t)) := by
  have hnull : (μ:Measure ℝ) ({0} : Set ℝ) = 0 :=
    measure_mono_null (show ({0} : Set ℝ) ⊆ {x : ℝ | ¬ 0<x} by simp) (ae_iff.mp hpos)
  have he := Measure.countable_meas_level_set_pos (μ:=(μ:Measure ℝ)) (show Measurable (fun x : ℝ => x⁻¹) from measurable_id.inv)
  have hae : ∀ᵐ t : ℝ, ¬ 0<(μ:Measure ℝ) {x : ℝ | x⁻¹=t} := by
    apply ae_iff.mpr
    simpa only [not_not] using he.measure_zero volume
  filter_upwards [ae_restrict_of_ae hae,self_mem_ae_restrict (measurableSet_Ioi (a:=(0:ℝ)))] with t hex ht
  have ht' : 0<t := ht
  have hsingle : (μ:Measure ℝ) {t⁻¹} = 0 := by
    apply measure_mono_null _ (le_zero_iff.mp (le_of_not_gt hex))
    intro x hx
    change x⁻¹=t
    rw [Set.mem_singleton_iff.mp hx,inv_inv]
  have hfr : (μ:Measure ℝ) (frontier (Ioo 0 t⁻¹))=0 := by
    rw [frontier_Ioo (inv_pos.mpr ht')]
    exact measure_union_null hnull hsingle
  apply Filter.Tendsto.mul_const (b:=t^(q-1))
  simpa only [tail,tail_level ht',measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ:Measure ℝ) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hfr)

private theorem weak_moments {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto ν atTop (𝓝 μ)) (hpos : ∀ᵐ x ∂(μ:Measure ℝ), 0<x)
    (hp : ∀ n, ∀ᵐ x ∂(ν n:Measure ℝ), 0<x)
    {C h q : ℝ} (hq : 0<q) (hqh : q<h)
    (hbound : ∀ n t, 0<t → tail (ν n) t ≤ C*t^(-h)) :
    Integrable (fun x : ℝ => x^(-q)) (μ:Measure ℝ) ∧
    Tendsto (fun n => ∫ x : ℝ, x^(-q) ∂(ν n:Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x^(-q) ∂(μ:Measure ℝ))) := by
  have hi := envelope_integrable C hq hqh
  have hd (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖weightedTail (ν n) q t‖ ≤ envelope q h C t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have ht' : 0<t := ht
    have ht0 : 0≤tail (ν n) t := ENNReal.toReal_nonneg
    have hpow := Real.rpow_nonneg ht'.le (q-1)
    rw [weightedTail,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht0 hpow),envelope]
    split
    · apply mul_le_of_le_one_left hpow
      have he := measureReal_mono (μ:=(ν n:Measure ℝ)) (Set.subset_univ {x | t<Y x})
      simpa [tail] using he
    · calc
        _ ≤ (C*t^(-h))*t^(q-1) := mul_le_mul_of_nonneg_right (hbound n t ht') hpow
        _ = _ := by rw [mul_assoc,← Real.rpow_add ht']; congr 2; ring
  have ht := weak_layers hw hpos q
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖weightedTail μ q t‖ ≤ envelope q h C t := by
    filter_upwards [ae_all_iff.mpr hd,ht] with t htn htd
    exact le_of_tendsto htd.norm (Eventually.of_forall htn)
  have conv := tendsto_integral_of_dominated_convergence (envelope q h C)
    (fun n => (weight_meas (ν n) q).aestronglyMeasurable) hi hd ht
  have il (ρ : ProbabilityMeasure ℝ) (hp' : ∀ᵐ x ∂(ρ:Measure ℝ), 0<x)
      (hdom : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖weightedTail ρ q t‖ ≤ envelope q h C t) :
      Integrable (fun x : ℝ => x^(-q)) (ρ:Measure ℝ) ∧
      (∫ x : ℝ, x^(-q) ∂(ρ:Measure ℝ)) = q*∫ t in Ioi 0, weightedTail ρ q t := by
    have hmatch : (fun x : ℝ => x^(-q)) =ᵐ[(ρ:Measure ℝ)] (fun x => Y x^q) := by
      filter_upwards [hp'] with x hx
      simp [Y,max_eq_left (inv_nonneg.mpr hx.le), Real.rpow_neg hx.le,Real.inv_rpow hx.le]
    have e := integral_layer (ρ:Measure ℝ) hq (hi.mono' (weight_meas ρ q).aestronglyMeasurable hdom)
    exact ⟨e.1.congr hmatch.symm,(integral_congr_ae hmatch).trans e.2⟩
  refine ⟨(il μ hpos hlim).1,?_⟩
  simp_rw [(fun n => (il (ν n) (hp n) (hd n)).2),(il μ hpos hlim).2]
  exact conv.const_mul q

/-- Law of the weighted average of the original leaf depths, normalized by
the square root of the number of leaves. -/
def weightedNormalized {k u : ℕ} (w : (p : SampleSpace k u) → Leaf p.val.tree → ℝ)
    (p : SampleSpace k u) : ℝ := weightedDepth p.val (w p)/Real.sqrt (k+1+u:ℕ)

def weightedLaw {k u : ℕ} (w : (p : SampleSpace k u) → Leaf p.val.tree → ℝ) : ProbabilityMeasure ℝ :=
  (uniform k u).map (measurable_of_finite (weightedNormalized w)).aemeasurable

private theorem weighted_cdf {k u : ℕ} (hu : k+1≤u) {c : ℝ} (hc : 0<c)
    (w : (p : SampleSpace k u) → Leaf p.val.tree → ℝ)
    (hw : ∀ p i, 0≤w p i) (hm : ∀ p i, p.val.flags i=true → c≤w p i)
    (x : ℝ) (hx : 0<x) :
    (weightedLaw w : Measure ℝ).real (Iio x) ≤
      (catalan k * (k+1).factorial : ℕ) * (2:ℝ)^(k+1)*(x/c)^(2*k+2) := by
  have hwcdf := small_ball k u hu (x/c) (div_pos hx hc).le
  rw [←unionLaw_cdf _ _ _ (div_pos hx hc).le] at hwcdf
  refine le_trans ?_ hwcdf
  simp only [measureReal_def,weightedLaw,unionLaw,ProbabilityMeasure.map_apply' _ _ measurableSet_Iio,
    ProbabilityMeasure.map_apply' _ _ measurableSet_Iic]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro p hp
  change weightedNormalized w p < x at hp
  change normalized p ≤ x/c
  apply (le_div_iff₀ hc).2
  rw [mul_comm,normalized,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right (weighted_lower p.val (w p) c hc.le (hw p) (hm p))
    (Real.sqrt_nonneg _)).trans hp.le

/-- Any weak limit of these concrete finite weighted laws has positive
support. This also rules out an atom at zero. -/
private theorem limit_positive {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto ν atTop (𝓝 μ)) {C : ℝ} (m : ℕ) (hm : 0<m)
    (hb : ∀ n x, 0<x → (ν n:Measure ℝ).real (Iio x) ≤ C*x^m) :
    ∀ᵐ x ∂(μ:Measure ℝ), 0<x := by
  have hle (x : ℝ) (hx : 0<x) : (μ:Measure ℝ).real (Iic 0) ≤ C*x^m := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (isOpen_Iio (a:=x))
    have hn (n : ℕ) : (ν n:Measure ℝ) (Iio x) ≤ ENNReal.ofReal (C*x^m) := by
      rw [←ENNReal.ofReal_toReal (measure_ne_top (ν n:Measure ℝ) (Iio x))]
      exact ENNReal.ofReal_le_ofReal (hb n x hx)
    have hlim := (measure_mono (μ:=(μ:Measure ℝ)) (Iic_subset_Iio.mpr hx)).trans
      (h.trans (liminf_le_of_frequently_le (Frequently.of_forall hn)))
    have hnn := (show 0≤(ν 0:Measure ℝ).real (Iio x) from ENNReal.toReal_nonneg).trans (hb 0 x hx)
    simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim
  have hz : (μ:Measure ℝ).real (Iic 0) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (g:=fun x : ℝ => C*x^m) (b:=𝓝[>] (0:ℝ)) tendsto_const_nhds _ _
    · have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [zero_pow hm.ne'] using (hx.pow m).const_mul C
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hle x hx
  have hz' := le_antisymm hz ENNReal.toReal_nonneg
  rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at hz'
  rw [ae_iff]
  simpa only [not_lt,←Iic_def] using hz'.resolve_right (measure_ne_top _ _)

/-- Once a weak limit of the actual normalized weighted depths is known,
the limit is positive and all subcritical inverse moments converge. No
regularity of the limiting distribution, and no limiting moment estimate,
needs to be supplied. The weights may depend on the tree and its marks. -/
theorem weighted_inverse_moment_convergence (k : ℕ) (u : ℕ → ℕ) (hu : ∀ n, k+1≤u n)
    (w : (n : ℕ) → (p : SampleSpace k (u n)) → Leaf p.val.tree → ℝ)
    {c : ℝ} (hc : 0<c) (hw : ∀ n p i, 0≤w n p i)
    (hm : ∀ n p i, p.val.flags i=true → c≤w n p i)
    (μ : ProbabilityMeasure ℝ) (hwk : Tendsto (fun n => weightedLaw (w n)) atTop (𝓝 μ))
    (q : ℝ) (hq : 0<q) (hqk : q<(2*k+2:ℕ)) :
    (∀ᵐ x ∂(μ:Measure ℝ), 0<x) ∧
    Integrable (fun x : ℝ => x^(-q)) (μ:Measure ℝ) ∧
    Tendsto (fun n => ∫ x : ℝ, x^(-q) ∂(weightedLaw (w n):Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x^(-q) ∂(μ:Measure ℝ))) := by
  let m : ℕ := 2*k+2
  let C : ℝ := (catalan k * (k+1).factorial : ℕ) * (2:ℝ)^(k+1)/c^m
  have hm' : 0<m := by dsimp [m]; omega
  have hb (n : ℕ) (x : ℝ) (hx : 0<x) :
      (weightedLaw (w n):Measure ℝ).real (Iio x) ≤ C*x^m := by
    refine (weighted_cdf (hu n) hc _ (hw n) (hm n) x hx).trans_eq ?_
    simp only [C,m,div_pow]; ring
  have hpos := limit_positive hwk m hm' hb
  refine ⟨hpos, weak_moments (C:=C) hwk hpos ?_ hq hqk ?_⟩
  · intro n
    exact limit_positive (show Tendsto (fun _ : ℕ => weightedLaw (w n)) atTop (𝓝 _) from tendsto_const_nhds) m hm'
      (fun _ => hb n)
  · intro n t ht
    have htail : tail (weightedLaw (w n)) t ≤ (weightedLaw (w n):Measure ℝ).real (Iio t⁻¹) := by
      rw [tail,tail_level ht]
      exact measureReal_mono Ioo_subset_Iio_self
    refine (htail.trans (hb n _ (inv_pos.mpr ht))).trans_eq ?_
    rw [←Real.rpow_natCast (t⁻¹),Real.inv_rpow ht.le,Real.rpow_neg ht.le]

end
end Research.MultiMarked
