import ExtensionRandomMultiMarked
import InverseMoments
import Mathlib.Data.Nat.Choose.Bounds

/-! Small values of the union of k+1 sampled leaf paths in the uniform
plane Catalan tree. The estimates below start from the actual cardinalities. -/
namespace Research.MultiMarked
open Finset Nat Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
open Classical

def population (k u : ℕ) := catalan (k+u) * (k+u+1).choose (k+1)

theorem population_count (k u : ℕ) : Nat.card (Samples (k+1+u) (k+1)) = population k u := by
  simpa [population,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sample_count (k+u) (k+1)

theorem population_pos (k u : ℕ) : 0 < population k u := by
  have hc : 0 < catalan (k+u) := by
    have h := Nat.centralBinom_pos (k+u)
    rw [←succ_mul_catalan_eq_centralBinom] at h
    exact Nat.pos_of_mul_pos_left h
  exact Nat.mul_pos hc (Nat.choose_pos (by omega))

private instance sampleFinite (k u : ℕ) : Finite (Samples (k+1+u) (k+1)) :=
  Nat.finite_of_card_ne_zero ((population_count k u).trans_ne (population_pos k u).ne')

private theorem denominator_lower (k u : ℕ) :
    u.centralBinom * u^k ≤ population k u * (k+1).factorial := by
  have central : u.centralBinom ≤ (k+u).centralBinom :=
    (Nat.choose_le_choose u (show 2*u ≤ 2*(k+u) by omega)).trans (Nat.choose_le_centralBinom u _)
  have e := Nat.pow_sub_le_descFactorial (k+u) k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at e
  have lower : u^k ≤ k.factorial*(k+u).choose k :=
    (Nat.pow_le_pow_left (by omega) k).trans e
  have a := Nat.succ_mul_choose_eq (k+u) k
  calc
    _ ≤ (k+u).centralBinom*(k.factorial*(k+u).choose k) := Nat.mul_le_mul central lower
    _ = _ := by
      rw [←succ_mul_catalan_eq_centralBinom,population,Nat.factorial_succ]
      simp only [Nat.succ_eq_add_one] at a
      linear_combination (catalan (k+u)*k.factorial) * a

/-- Successively shortening the top argument of the central binomial
coefficient costs a factor at least two as long as j≤u. -/
private theorem oriented_choose (u j : ℕ) (hj : j ≤ u) :
    2^j*(2*u-j).choose u ≤ u.centralBinom := by
  induction j with
  | zero => simp [Nat.centralBinom]
  | succ j ih =>
    have h := ih (by omega)
    let t := 2*u-(j+1)
    have ht : t+1=2*u-j := by dsimp [t]; omega
    have hpos : 0 < t+1-u := by dsimp [t]; omega
    have hle : 2*(t+1-u) ≤ t+1 := by dsimp [t]; omega
    have e := Nat.choose_mul_succ_eq t u
    have lc : 2*t.choose u ≤ (t+1).choose u := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc
        _ = t.choose u*(2*(t+1-u)) := by ring
        _ ≤ t.choose u*(t+1) := Nat.mul_le_mul_left _ hle
        _ = _ := e
    rw [← ht] at h
    exact (show 2^(j+1)*t.choose u = 2^j*(2*t.choose u) by ring).le.trans
      ((Nat.mul_le_mul_left _ lc).trans h)

/-- Polynomial atom bound before normalization. The number of marks is
k+1, so the power on the union length in the local bound is 2k+1. -/
theorem atom_upper (k u j : ℕ) (hu : 0<u) :
    Nat.card (Atom k u j)*u^(k+1) ≤
      catalan k*(k+1).factorial * (j+2*k)^(2*k+1) * population k u := by
  by_cases h : 0<j ∧ j≤u
  · have e := forest_closed h.1 h.2
    have ff : u*(2^j*Nat.card (Forest j u)) ≤ j*u.centralBinom := by
      calc
        _ ≤ 2^j*((2*u-j)*Nat.card (Forest j u)) := by
          have b : u ≤ 2*u-j := by omega
          calc
            _ = 2^j*(u*Nat.card (Forest j u)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)
        _ = j*(2^j*(2*u-j).choose u) := by rw [e]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (oriented_choose u j h.2)
    have hb : (2*k+j).choose j ≤ (j+2*k)^(2*k) := by
      rw [Nat.choose_symm_of_eq_add (a:=j) (b:=2*k) (by omega), Nat.add_comm]
      exact Nat.choose_le_pow ..
    rw [atom_count]
    calc
      _ = catalan k*((2*k+j).choose j) * (u*(2^j*Nat.card (Forest j u))) * u^k := by ring
      _ ≤ catalan k*((j+2*k)^(2*k)) * (j*u.centralBinom) * u^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) ff)
      _ = catalan k*((j+2*k)^(2*k)*j)*(u.centralBinom*u^k) := by ring
      _ ≤ catalan k*((j+2*k)^(2*k)*(j+2*k))*(population k u*(k+1).factorial) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (denominator_lower k u)
      _ = _ := by ring
  · rw [atom_impossible k (by omega),zero_mul]; omega

abbrev LengthAtom (k u r : ℕ) := {p : Samples (k+1+u) (k+1) // p.val.unionSize=r}
abbrev Below (k u r : ℕ) := {p : Samples (k+1+u) (k+1) // p.val.unionSize≤r}

private theorem length_atom_upper (k u r : ℕ) (hu : 0<u) :
    Nat.card (LengthAtom k u r)*u^(k+1) ≤
      catalan k*(k+1).factorial * r^(2*k+1) * population k u := by
  by_cases hr : 2*k ≤ r
  · let e : LengthAtom k u r ≃ Atom k u (r-2*k) := {
      toFun p := ⟨p.val.val,p.val.2.2,p.val.2.1,by rw [p.2]; omega⟩
      invFun q := ⟨⟨q.val,q.2.2.1,q.2.1⟩,by rw [q.2.2.2]; omega⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    rw [Nat.card_congr e]
    simpa [Nat.sub_add_cancel hr] using atom_upper k u (r-2*k) hu
  · haveI : IsEmpty (LengthAtom k u r) := ⟨fun p => by
      have e := p.val.2.2
      have h := minimum_union p.val.val (by omega)
      rw [p.2,e] at h; omega⟩
    simp [Nat.card_of_isEmpty]

private theorem below_eq_sum (k u r : ℕ) :
    Nat.card (Below k u r) = ∑ i ∈ range (r+1), Nat.card (LengthAtom k u i) := by
  let e : Below k u r ≃ Σ i : Fin (r+1), LengthAtom k u i := {
    toFun p := ⟨⟨p.val.val.unionSize,by have := p.2; omega⟩,⟨p.val,rfl⟩⟩
    invFun q := ⟨q.2.val,q.2.2.le.trans (show q.1.val≤r by omega)⟩
    left_inv _ := rfl
    right_inv := by
      rintro ⟨⟨i,hi⟩,p,hp⟩
      change p.val.unionSize=i at hp
      subst i
      rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun i => Nat.card (LengthAtom k u i)) (r+1)

/-- Exact small-value exponent for normalized path-union length, in integer
units. There are k+1 fixed distinct marked leaves and u additional leaves. -/
theorem small_ball_count (k u r : ℕ) (hu : 0<u) :
    Nat.card (Below k u r)*u^(k+1) ≤
      catalan k*(k+1).factorial * r^(2*k+2) * population k u := by
  rw [below_eq_sum,Finset.sum_mul,Finset.sum_range_succ']
  have hz := length_atom_upper k u 0 hu
  simp only [Nat.zero_pow (by omega : 0 < 2*k+1),Nat.mul_zero,zero_mul,Nat.le_zero] at hz
  rw [hz,add_zero]
  calc
    _ ≤ ∑ _i ∈ range r, (catalan k*(k+1).factorial*r^(2*k+1)*population k u) := by
      apply sum_le_sum
      intro i hi
      refine (length_atom_upper k u (i+1) hu).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) _))
    _ = _ := by simp [pow_succ]; ring

/-- Uniform probability that the union length divided by the square root of
the number of leaves is at most x. -/
def unionCDF (k u : ℕ) (x : ℝ) : ℝ :=
  Nat.card (Below k u ⌊x * Real.sqrt (k+1+u : ℕ)⌋₊) / (population k u : ℝ)

/-- The sample is a uniformly random actual Catalan tree with a uniformly
random subset of k+1 distinct leaf positions. The constant depends only on
the number of marks, uniformly for at least twice that many leaves. -/
theorem small_ball (k u : ℕ) (hu : k+1 ≤ u) (x : ℝ) (hx : 0 ≤ x) :
    unionCDF k u x ≤ (catalan k * (k+1).factorial : ℕ) * (2:ℝ)^(k+1)*x^(2*k+2) := by
  let n := k+1+u
  let r := ⌊x * Real.sqrt (n:ℝ)⌋₊
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0<u by omega)
  have hpop : (0:ℝ) < population k u := by exact_mod_cast population_pos k u
  have h := small_ball_count k u r (by omega)
  have hh : (Nat.card (Below k u r):ℝ)*(u:ℝ)^(k+1) ≤
      (catalan k * (k+1).factorial : ℕ)*(r:ℝ)^(2*k+2)*(population k u:ℝ) := by exact_mod_cast h
  have hr : (r:ℝ) ≤ x * Real.sqrt (n:ℝ) := Nat.floor_le (mul_nonneg hx (Real.sqrt_nonneg _))
  have hn : (n:ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast (show n ≤ 2*u by dsimp [n]; omega)
  have hr' : (r:ℝ)^(2*k+2) ≤ x^(2*k+2)*(2*(u:ℝ))^(k+1) := by
    calc
      _ ≤ (x*Real.sqrt (n:ℝ))^(2*k+2) := pow_le_pow_left₀ (by positivity) hr _
      _ = x^(2*k+2)*(n:ℝ)^(k+1) := by
        rw [mul_pow,show 2*k+2=2*(k+1) by omega,pow_mul (Real.sqrt _),
          Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (pow_nonneg hx _)
  change (Nat.card (Below k u r):ℝ)/(population k u:ℝ) ≤ _
  apply (div_le_iff₀ hpop).2
  apply le_of_mul_le_mul_right _ (pow_pos hu' (k+1))
  calc
    _ ≤ _ := hh
    _ ≤ (catalan k * (k+1).factorial : ℕ)*(x^(2*k+2)*(2*(u:ℝ))^(k+1))*(population k u:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by positivity)) hpop.le
    _ = _ := by rw [mul_pow]; ring

abbrev SampleSpace (k u : ℕ) := Samples (k+1+u) (k+1)
private noncomputable instance (k u : ℕ) : Fintype (SampleSpace k u) := Fintype.ofFinite _
private instance (k u : ℕ) : Nonempty (SampleSpace k u) :=
  Nat.card_pos_iff.mp ((population_count k u).symm ▸ population_pos k u) |>.1
private instance (k u : ℕ) : MeasurableSpace (SampleSpace k u) := ⊤
private instance (k u : ℕ) : MeasurableSingletonClass (SampleSpace k u) := ⟨fun _ => trivial⟩

def uniform (k u : ℕ) : ProbabilityMeasure (SampleSpace k u) :=
  ⟨(PMF.uniformOfFintype (SampleSpace k u)).toMeasure, inferInstance⟩

def normalized {k u : ℕ} (p : SampleSpace k u) : ℝ :=
  (p.val.unionSize:ℝ)/Real.sqrt (k+1+u : ℕ)

/-- Law of the normalized union of the paths to the marked leaves. -/
def unionLaw (k u : ℕ) : ProbabilityMeasure ℝ :=
  (uniform k u).map (measurable_of_finite (normalized (k:=k) (u:=u))).aemeasurable

theorem unionLaw_cdf (k u : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (unionLaw k u : Measure ℝ).real (Iic x) = unionCDF k u x := by
  let n := k+1+u
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by dsimp [n]; omega))
  let r := ⌊x * Real.sqrt (n:ℝ)⌋₊
  have heq : normalized (k:=k) (u:=u) ⁻¹' Iic x = {p | p.val.unionSize≤r} := by
    ext p
    change ((p.val.unionSize:ℝ)/Real.sqrt (n:ℝ) ≤ x) ↔ p.val.unionSize≤r
    rw [div_le_iff₀ hroot]
    exact (Nat.le_floor_iff (mul_nonneg hx hroot.le)).symm
  rw [measureReal_def,show (unionLaw k u : Measure ℝ) (Iic x) =
      (uniform k u : Measure (SampleSpace k u)) (normalized ⁻¹' Iic x) from
      (uniform k u).map_apply' _ measurableSet_Iic, heq]
  let s : Set (SampleSpace k u) := {p | p.val.unionSize ≤ r}
  haveI : Fintype s := Fintype.ofFinite _
  change ((PMF.uniformOfFintype (SampleSpace k u)).toMeasure s).toReal = _
  rw [PMF.toMeasure_uniformOfFintype_apply s (Set.toFinite s).measurableSet,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,←Nat.card_eq_fintype_card,population_count]
  rfl

private theorem normalized_pos {k u : ℕ} (hu : 0<u) (p : SampleSpace k u) :
    0 < normalized p := by
  have h : 0<p.val.unionSize := by
    have a := p.2.1
    have b := p.2.2
    rcases p with ⟨p,hp⟩
    cases p with
    | leaf c => change 1=k+1+u at a; omega
    | branch l r =>
      change l.selected+r.selected=k+1 at b
      change 0<l.unionSize+r.unionSize+(if 0<l.selected then 1 else 0)+(if 0<r.selected then 1 else 0)
      split <;> split <;> omega
  apply _root_.div_pos (by exact_mod_cast h)
  exact Real.sqrt_pos.2 (by exact_mod_cast (show 0<k+1+u by omega))

theorem unionLaw_positive (k u : ℕ) (hu : 0<u) : ∀ᵐ x ∂(unionLaw k u : Measure ℝ), 0<x := by
  rw [unionLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (measurable_of_finite (normalized (k:=k) (u:=u))).aemeasurable
    measurableSet_Ioi).2
  exact ae_of_all _ (normalized_pos hu)

open Research.InverseMoments

def envelope (q h C t : ℝ) : ℝ :=
  if t ≤ 1 then t^(q-1) else C*t^(q-1-h)

theorem envelope_integrable {q h : ℝ} (C : ℝ) (hq : 0<q) (hqh : q<h) :
    IntegrableOn (envelope q h C) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have hi := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<q-1)
        (a:=(0:ℝ)) (b:=(1:ℝ))).1
    exact hi.congr_fun (fun t ht => by simp [envelope,ht.2]) measurableSet_Ioc
  · have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : q-1-h < -1) (by norm_num : (0:ℝ)<1)).const_mul C
    exact IntegrableOn.congr_fun hi (fun t ht => by simp [envelope,not_le.mpr (show 1<t from ht)]) measurableSet_Ioi

private theorem small_tail (k u : ℕ) (hu : k+1 ≤ u) (t : ℝ) (ht : 0<t) :
    tail (unionLaw k u) t ≤
      ((catalan k * (k+1).factorial : ℕ) * (2:ℝ)^(k+1)) * (t⁻¹)^(2*k+2) := by
  calc
    _ ≤ (unionLaw k u : Measure ℝ).real (Iic t⁻¹) := measureReal_mono ?_
    _ ≤ _ := by rw [unionLaw_cdf k u _ (inv_pos.mpr ht).le]; exact small_ball k u hu _ (inv_pos.mpr ht).le
  · intro x hx
    change t < max x⁻¹ 0 at hx
    rcases lt_max_iff.mp hx with h|h
    · have hx' := inv_pos.mp (ht.trans h)
      exact ((lt_inv_comm₀ hx' ht).2 (by simpa using h)).le
    · linarith

/-- For fixed m=k+1, uniformly over all sample sizes N≥2m, every positive
moment of the reciprocal normalized union length below 2m is bounded. -/
theorem subcritical_inverse_moments (k : ℕ) (q : ℝ) (hq : 0<q) (hqk : q<(2*k+2:ℕ)) :
    ∃ M : ℝ, ∀ u : ℕ, k+1 ≤ u →
      Integrable (fun x : ℝ => x^(-q)) (unionLaw k u : Measure ℝ) ∧
      (∫ x : ℝ, x^(-q) ∂(unionLaw k u : Measure ℝ)) ≤ M := by
  let h : ℝ := 2*k+2
  let C : ℝ := (catalan k * (k+1).factorial:ℕ) * (2:ℝ)^(k+1)
  have hh : q<h := by simpa [h] using hqk
  have hi := envelope_integrable C hq hh
  refine ⟨q*(∫ t in Ioi (0:ℝ), envelope q h C t),?_⟩
  intro u hu
  let μ : Measure ℝ := (unionLaw k u : Measure ℝ)
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (unionLaw k u : Measure ℝ))
  have hm : Measurable (weightedTail μ q) := by
    have ht : Antitone (tail μ) := fun _ _ hab => measureReal_mono (fun _ hx => lt_of_le_of_lt hab hx)
    exact ht.measurable.mul (measurable_id.pow_const _)
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖weightedTail μ q t‖ ≤ envelope q h C t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0<t := ht
    have hw := Real.rpow_nonneg ht'.le (q-1)
    have hnn : 0 ≤ tail μ t := ENNReal.toReal_nonneg
    rw [weightedTail,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hnn hw),envelope]
    split
    · exact mul_le_of_le_one_left hw (by
        have he := measureReal_mono (μ:=μ) (Set.subset_univ {x | t < Y x})
        simpa [tail] using he)
    · have ht1 := small_tail k u hu t ht'
      calc
        tail μ t*t^(q-1) ≤ (C*(t⁻¹)^(2*k+2))*t^(q-1) := mul_le_mul_of_nonneg_right ht1 hw
        _ = C*t^(q-1-h) := by
          rw [mul_assoc,←Real.rpow_natCast (t⁻¹),Real.inv_rpow ht'.le,← Real.rpow_neg ht'.le,
            ← Real.rpow_add ht']
          congr 2
          push_cast
          dsimp [h]
          ring
  have ht := hi.mono' hm.aestronglyMeasurable hd
  have il := integral_layer μ hq ht
  have hmom : (fun x : ℝ => x^(-q)) =ᵐ[μ] (fun x => Y x^q) := by
    filter_upwards [unionLaw_positive k u (by omega)] with x hx
    simp [Y,max_eq_left (inv_nonneg.mpr hx.le),Real.rpow_neg hx.le,Real.inv_rpow hx.le]
  refine ⟨il.1.congr hmom.symm,?_⟩
  change (∫ x, x^(-q) ∂μ) ≤ _
  rw [integral_congr_ae hmom,il.2]
  apply mul_le_mul_of_nonneg_left _ hq.le
  apply integral_mono_ae ht hi
  filter_upwards [hd] with t ht'
  exact (le_abs_self _).trans ht'

end
end Research.MultiMarked
