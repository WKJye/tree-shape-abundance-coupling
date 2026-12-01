import ExtensionRandomRadial
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Weak convergence of the actual finite marked path-union laws. In the
squared coordinate the limiting law is mathlib's Gamma(k+1, rate 1).
Each lattice mass is spread over a half-open interval in this coordinate;
Fatou on open sets retains all the mass at the limit. -/
namespace Research.MultiMarked
open Finset Filter Real MeasureTheory ProbabilityTheory Set Function BoundedContinuousFunction
open scoped ENNReal Topology
noncomputable section
open Classical

private def scale (k u : ℕ) : ℝ := Real.sqrt (k+1+u:ℕ)
private def location (k u j : ℕ) : ℝ := ((j+2*k:ℕ):ℝ)/scale k u

def squareCoordinate (x : ℝ) : ℝ := x^2/4
def radialCoordinate (y : ℝ) : ℝ := 2*Real.sqrt y

private theorem continuous_square : Continuous squareCoordinate := by unfold squareCoordinate; fun_prop
private theorem continuous_radial : Continuous radialCoordinate := by unfold radialCoordinate; fun_prop
private theorem scale_pos (k u : ℕ) : 0<scale k u := by unfold scale; positivity

def squaredLaw (k u : ℕ) : ProbabilityMeasure ℝ :=
  (unionLaw k u).map continuous_square.measurable.aemeasurable

def standardGamma (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure (k+1:ℝ) 1,isProbabilityMeasureGamma (by positivity) zero_lt_one⟩

private theorem scale_grows (k : ℕ) : Tendsto (scale k) atTop atTop := by
  have hs : Tendsto (fun u : ℕ => (k+1:ℝ)+(u:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  unfold scale
  simpa [Real.sqrt_eq_rpow,Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hs

private def index (k u : ℕ) (z : ℝ) : ℕ := ⌊z*scale k u⌋₊

private theorem grid_limit (k : ℕ) (z : ℝ) (hz : 0≤z) :
    Tendsto (fun u => (index k u z:ℝ)/scale k u) atTop (𝓝 z) := by
  have hs := (scale_grows k).const_div_atTop 1
  have hlow : Tendsto (fun u => z-1/scale k u) atTop (𝓝 z) := by simpa using tendsto_const_nhds.sub hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro u
    have h := Nat.lt_floor_add_one (z*scale k u)
    change z-1/scale k u ≤ (⌊z*scale k u⌋₊:ℝ)/scale k u
    apply (le_div_iff₀ (scale_pos k u)).2
    rw [sub_mul,div_mul_cancel₀ _ (scale_pos k u).ne']; linarith
  · intro u
    exact (div_le_iff₀ (scale_pos k u)).2 (Nat.floor_le (mul_nonneg hz (scale_pos k u).le))

private def leftEnd (k u j : ℕ) : ℝ := squareCoordinate ((j:ℝ)/scale k u)
private def cell (k u j : ℕ) : Set ℝ := Ico (leftEnd k u j) (leftEnd k u (j+1))
private def factor (k u j : ℕ) : ℝ := ((j:ℝ)/scale k u)/2 + 1/(4*scale k u)

private theorem factor_pos (k u j : ℕ) : 0<factor k u j := by
  have h := scale_pos k u
  unfold factor; positivity

private theorem cell_width (k u j : ℕ) :
    leftEnd k u (j+1)-leftEnd k u j = factor k u j/scale k u := by
  simp only [leftEnd,squareCoordinate,factor,Nat.cast_add,Nat.cast_one]
  have h := (scale_pos k u).ne'
  field_simp; ring

private theorem cell_contains (k u : ℕ) {y : ℝ} (hy : 0<y) :
    y∈cell k u (index k u (radialCoordinate y)) := by
  let z := radialCoordinate y
  have hz : 0<z := mul_pos (by norm_num) (Real.sqrt_pos.2 hy)
  have Z : z^2=4*y := by dsimp [z,radialCoordinate]; rw [mul_pow,Real.sq_sqrt hy.le]; ring
  have hL := Nat.floor_le (mul_nonneg hz.le (scale_pos k u).le)
  have hR := Nat.lt_floor_add_one (z*scale k u)
  let j := index k u z
  have L : (j:ℝ)/scale k u ≤ z := (div_le_iff₀ (scale_pos k u)).2 hL
  have R : z < ((j:ℝ)+1)/scale k u := (lt_div_iff₀ (scale_pos k u)).2 hR
  change ((j:ℝ)/scale k u)^2/4 ≤ y ∧ y < ((j+1:ℕ)/scale k u)^2/4
  push_cast
  have hJ : 0≤(j:ℝ)/scale k u := div_nonneg (Nat.cast_nonneg _) (scale_pos _ _).le
  constructor
  · nlinarith [sq_le_sq' (by linarith : -z≤(j:ℝ)/scale k u) L]
  · nlinarith [sq_lt_sq' (by linarith : -(((j:ℝ)+1)/scale k u) < z) R]

private def keep (k u : ℕ) (G : Set ℝ) (j : ℕ) : Set ℝ :=
  {location k u j} ∩ squareCoordinate ⁻¹' G

private def piece (k u : ℕ) (G : Set ℝ) (j : ℕ) : ℝ → ℝ≥0∞ :=
  (cell k u j).indicator (fun _ => (unionLaw k u:Measure ℝ) (keep k u G j) /
    ENNReal.ofReal (factor k u j/scale k u))

private def smear (k u : ℕ) (G : Set ℝ) (y : ℝ) : ℝ≥0∞ := ∑' j, piece k u G j y

private theorem piece_meas (k u : ℕ) (G : Set ℝ) (j : ℕ) : Measurable (piece k u G j) :=
  measurable_const.indicator measurableSet_Ico

private theorem smear_meas (k u : ℕ) (G : Set ℝ) : Measurable (smear k u G) :=
  Measurable.ennreal_tsum (fun j => piece_meas k u G j)

private theorem piece_mass (k u : ℕ) (G : Set ℝ) (j : ℕ) :
    ∫⁻ y, piece k u G j y = (unionLaw k u:Measure ℝ) (keep k u G j) := by
  rw [piece,cell,lintegral_indicator measurableSet_Ico, setLIntegral_const,Real.volume_Ico,cell_width]
  exact ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (div_pos (factor_pos _ _ _) (scale_pos _ _)))
    ENNReal.ofReal_ne_top

private theorem smear_mass (k u : ℕ) (G : Set ℝ) (hG : MeasurableSet G) :
    ∫⁻ y, smear k u G y ≤ (squaredLaw k u:Measure ℝ) G := by
  unfold smear
  rw [lintegral_tsum (fun j => (piece_meas k u G j).aemeasurable)]
  simp_rw [piece_mass]
  have dis : Pairwise (Disjoint on keep k u G) := by
    intro a b hab
    refine Disjoint.mono inter_subset_left inter_subset_left (Set.disjoint_singleton.mpr ?_)
    intro he
    have hnat : a+2*k=b+2*k := by
      exact_mod_cast (div_left_inj' (scale_pos k u).ne').mp he
    exact hab (by omega)
  have mes (j : ℕ) : MeasurableSet (keep k u G j) :=
    (measurableSet_singleton _).inter (continuous_square.measurable hG)
  rw [← measure_iUnion dis mes,squaredLaw,ProbabilityMeasure.map_apply' _ _ hG]
  apply measure_mono
  exact iUnion_subset fun _ => inter_subset_right

private theorem gamma_height (k : ℕ) {y : ℝ} (hy : 0<y) :
    radialDensity k (radialCoordinate y) / (radialCoordinate y/2) =
    gammaPDFReal (k+1:ℝ) 1 y := by
  let z := radialCoordinate y
  have Z : z^2=4*y := by dsimp [z,radialCoordinate]; rw [mul_pow,Real.sq_sqrt hy.le]; ring
  have hz : z≠0 := (mul_pos (by norm_num) (Real.sqrt_pos.2 hy)).ne'
  change radialDensity k z /(z/2) = _
  rw [gammaPDFReal,if_pos hy.le,Real.one_rpow,Real.Gamma_nat_eq_factorial,add_sub_cancel_right,
    Real.rpow_natCast,one_mul,radialDensity,pow_succ,pow_mul,Z,mul_pow]
  have he : -(4*y)/4 = -y := by ring
  rw [he]; field_simp; ring

private theorem lower_at (k : ℕ) (G : Set ℝ) (hG : IsOpen G) {y : ℝ}
    (hy : 0<y) (hg : y∈G) :
    gammaPDF (k+1:ℝ) 1 y ≤ atTop.liminf (fun u => smear k u G y) := by
  let z := radialCoordinate y
  let j := fun u => index k u z
  have hz : 0<z := mul_pos (by norm_num) (Real.sqrt_pos.2 hy)
  have hj : Tendsto (fun u => (j u:ℝ)/scale k u) atTop (𝓝 z) := grid_limit k z hz.le
  have hm := radial_local_limit k j hz hj
  change Tendsto (fun u => scale k u * radialMass k u (j u)) atTop (𝓝 (radialDensity k z)) at hm
  have hinv := (scale_grows k).const_div_atTop 1
  have hfac : Tendsto (fun u => factor k u (j u)) atTop (𝓝 (z/2)) := by
    have h := (hj.div_const 2).add (hinv.div_const 4)
    convert h using 2
    · unfold factor; ring
    · ring
  have hheight := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hm.div hfac (by positivity : z/2≠0)))
  have hloc : Tendsto (fun u => location k u (j u)) atTop (𝓝 z) := by
    simpa [location,Nat.cast_add,Nat.cast_mul,add_div] using hj.add ((scale_grows k).const_div_atTop (2*k:ℝ))
  have htag : Tendsto (fun u => squareCoordinate (location k u (j u))) atTop (𝓝 y) := by
    have Z : squareCoordinate z=y := by
      dsimp [z,squareCoordinate,radialCoordinate]; rw [mul_pow,Real.sq_sqrt hy.le]; ring
    rw [←Z]
    exact continuous_square.continuousAt.tendsto.comp hloc
  have equal : ∀ᶠ u in atTop, ENNReal.ofReal (scale k u*radialMass k u (j u)/factor k u (j u)) =
      piece k u G (j u) y := by
    filter_upwards [htag.eventually (hG.mem_nhds hg)] with u hu
    have keep_eq : keep k u G (j u) = {location k u (j u)} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr hu)
    rw [piece,indicator_of_mem (cell_contains k u hy),keep_eq]
    have A : (unionLaw k u:Measure ℝ) {location k u (j u)} =
        ENNReal.ofReal (radialMass k u (j u)) := by
      rw [←radialMass_eq_singleton,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    rw [A,←ENNReal.ofReal_div_of_pos (div_pos (factor_pos _ _ _) (scale_pos _ _))]
    congr 1
    field_simp; ring
  have H : Tendsto (fun u => piece k u G (j u) y) atTop (𝓝 (gammaPDF (k+1:ℝ) 1 y)) := by
    rw [gammaPDF,←gamma_height k hy]
    exact hheight.congr' equal
  rw [←H.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (fun u => ENNReal.le_tsum (j u)))

/-- The square of the true normalized length divided by four converges
weakly to the Gamma law with shape k+1 and rate 1. -/
theorem squaredLaw_tendsto_gamma (k : ℕ) :
    Tendsto (squaredLaw k) atTop (𝓝 (standardGamma k)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hfn
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure (f:=f) hfn
  intro G hG
  change (volume.withDensity (gammaPDF (k+1:ℝ) 1)) G ≤ _
  rw [withDensity_apply _ hG.measurableSet,←lintegral_indicator hG.measurableSet]
  calc
    _ ≤ ∫⁻ y : ℝ, atTop.liminf (fun u => smear k u G y) := by
      apply lintegral_mono_ae
      filter_upwards [(Set.countable_singleton (0:ℝ)).ae_not_mem volume] with y hy
      have hy' : y ≠ 0 := hy
      by_cases hg : y∈G
      · rw [indicator_of_mem hg]
        rcases lt_or_gt_of_ne hy' with hn|hp
        · rw [gammaPDF_of_neg hn]; exact zero_le _
        · exact lower_at k G hG hp hg
      · simp [hg]
    _ ≤ atTop.liminf (fun u => ∫⁻ y, smear k u G y) := lintegral_liminf_le (fun u => smear_meas k u G)
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall (fun u => smear_mass k u G hG.measurableSet))

/-- The classical radial law itself, with all Borel continuity sets
included by weak convergence. -/
theorem unionLaw_tendsto_radial (k : ℕ) :
    Tendsto (unionLaw k) atTop
      (𝓝 ((standardGamma k).map continuous_radial.measurable.aemeasurable)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (squaredLaw_tendsto_gamma k) continuous_radial
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  apply Subtype.ext
  change Measure.map radialCoordinate (Measure.map squareCoordinate (unionLaw k u:Measure ℝ)) = _
  rw [Measure.map_map continuous_radial.measurable continuous_square.measurable]
  have hident : radialCoordinate ∘ squareCoordinate =ᵐ[(unionLaw k u:Measure ℝ)] id := by
    filter_upwards [unionLaw_positive k u hu] with x hx
    simp only [Function.comp_apply,radialCoordinate,squareCoordinate,id_eq]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hx.le]
    norm_num; ring
  rw [Measure.map_congr hident,Measure.map_id]
  rfl

/-- Every real cutoff is a continuity point of the squared limiting law. -/
theorem squared_cdf_limit (k : ℕ) (y : ℝ) :
    Tendsto (fun u => (squaredLaw k u:Measure ℝ).real (Iic y)) atTop
      (𝓝 (gammaCDFReal (k+1:ℝ) 1 y)) := by
  have hfr : (standardGamma k:Measure ℝ) (frontier (Iic y))=0 := by
    rw [frontier_Iic]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton y)
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (squaredLaw_tendsto_gamma k) hfr
  have hprob : IsProbabilityMeasure (gammaMeasure (k+1:ℝ) 1) :=
    isProbabilityMeasureGamma (by positivity) zero_lt_one
  rw [gammaCDFReal,cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top (standardGamma k:Measure ℝ) _)).comp hlim

/-- Inclusive finite cutoff in the original radius. This includes x=0
and thresholds landing exactly on an atom of the discrete distribution. -/
theorem radial_cdf_limit (k : ℕ) (x : ℝ) (hx : 0≤x) :
    Tendsto (fun u => (unionLaw k u:Measure ℝ).real (Iic x)) atTop
      (𝓝 (gammaCDFReal (k+1:ℝ) 1 (x^2/4))) := by
  apply (squared_cdf_limit k (x^2/4)).congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [measureReal_def,squaredLaw,ProbabilityMeasure.map_apply' _ _ measurableSet_Iic]
  apply measureReal_congr
  filter_upwards [unionLaw_positive k u hu] with z hz
  change (z^2/4≤x^2/4) = (z≤x)
  apply propext
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4),sq_le_sq,abs_of_pos hz,abs_of_nonneg hx]

/-- For one marked leaf the finite distribution tends to the explicit
Rayleigh distribution, including its left endpoint. -/
theorem single_leaf_rayleigh_cdf (x : ℝ) (hx : 0≤x) :
    Tendsto (fun u => (unionLaw 0 u:Measure ℝ).real (Iic x)) atTop
      (𝓝 (1-Real.exp (-(x^2/4)))) := by
  have h := radial_cdf_limit 0 x hx
  convert h using 2
  norm_num only [Nat.cast_zero,zero_add]
  rw [gammaCDFReal_eq_integral zero_lt_one zero_lt_one]
  have hd : gammaPDFReal 1 1 = (Ici (0:ℝ)).indicator (fun y => Real.exp (-y)) := by
    funext y
    by_cases hy : 0≤y <;> simp [gammaPDFReal,Set.indicator,hy]
  rw [hd,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by positivity : 0≤x^2/4),
    intervalIntegral.integral_comp_neg]
  simp

end
end Research.MultiMarked
