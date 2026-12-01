import ExtensionRandomSmallBall

/-! The local limit for the actual marked path-union atoms. The number of
marks is k+1 and u is the number of unmarked leaves. -/
namespace Research.MultiMarked
open Finset Filter Real MeasureTheory Set
open scoped Topology
noncomputable section

/-- The factor left after extracting the central binomial coefficient
from the oriented-forest count. -/
def tilt (u j : ℕ) : ℝ := (2:ℝ)^j*((2*u-j).choose u:ℝ)/(u.centralBinom:ℝ)

private theorem tilt_zero (u : ℕ) : tilt u 0 = 1 := by
  have h : (u.centralBinom:ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos u).ne'
  simp only [tilt,pow_zero,one_mul,Nat.sub_zero]
  exact div_self h

private theorem tilt_pos {u j : ℕ} (hj : j ≤ u) : 0 < tilt u j := by
  have p : 0 < (2*u-j).choose u := Nat.choose_pos (by omega)
  have c := Nat.centralBinom_pos u
  unfold tilt; positivity

private theorem tilt_step {u i : ℕ} (hi : i < u) :
    tilt u (i+1) = tilt u i * (2*((u:ℝ)-i)/(2*u-i)) := by
  let m := 2*u-(i+1)
  have e := Nat.choose_mul_succ_eq m u
  have hm : m+1=2*u-i := by dsimp [m]; omega
  rw [hm,show 2*u-i-u=u-i by omega] at e
  have E : (m.choose u:ℝ)*(2*(u:ℝ)-i) = ((2*u-i).choose u:ℝ)*((u:ℝ)-i) := by
    convert congrArg (Nat.cast : ℕ → ℝ) e using 1  <;> push_cast [Nat.cast_sub (by omega : i ≤ 2*u),
      Nat.cast_sub hi.le]  <;> ring
  have hn : 2*(u:ℝ)-i ≠ 0 := by
    have h : (i:ℝ) < u := by exact_mod_cast hi
    linarith [Nat.cast_nonneg i (α:=ℝ)]
  have hc : (u.centralBinom:ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos u).ne'
  unfold tilt
  change (2:ℝ)^(i+1)*(m.choose u:ℝ)/(u.centralBinom:ℝ) = _
  rw [pow_succ]
  field_simp [hc,hn]
  linear_combination (2^i*2*(u.centralBinom:ℝ))*E

private theorem step_bounds {u i j : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j < u) :
    -i/(2*(u-j)) ≤ log (2*(u-i)/(2*u-i)) ∧ log (2*(u-i)/(2*u-i)) ≤ -i/(2*u) := by
  have ha : 0 < 2*(u-i) := by linarith
  have hb : 0 < 2*u-i := by linarith
  have hu : 0 < 2*u := by linarith
  have hj' : 0 < 2*(u-j) := by linarith
  have h₁ := log_le_sub_one_of_pos (div_pos ha hb)
  have h₂ := log_le_sub_one_of_pos (div_pos hb ha)
  rw [show (2*u-i)/(2*(u-i))=(2*(u-i)/(2*u-i))⁻¹ by rw [inv_div], log_inv] at h₂
  constructor
  · calc
      _ ≤ -i/(2*(u-i)) := by
        apply (div_le_div_iff₀ hj' ha).2
        nlinarith [mul_nonneg hi (sub_nonneg.mpr hij)]
      _ ≤ _ := by
        have : (2*u-i)/(2*(u-i))-1 = i/(2*(u-i)) := by field_simp; ring
        rw [inv_div,this] at h₂
        rw [neg_div]; linarith
  · calc
      _ ≤ 2*(u-i)/(2*u-i)-1 := h₁
      _ = -i/(2*u-i) := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hb hu).2
        nlinarith [sq_nonneg i]

/-- Two quadratic exponents sandwich the exact logarithm. The bounds
hold uniformly for every j < u, including j=0. -/
theorem log_tilt_bounds {u j : ℕ} (hj : j < u) :
    -((j:ℝ)*(j-1))/(4*(u-j)) ≤ log (tilt u j) ∧
      log (tilt u j) ≤ -((j:ℝ)*(j-1))/(4*u) := by
  have J : (j:ℝ) < u := by exact_mod_cast hj
  have hu : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  suffices H : ∀ a : ℕ, a ≤ j →
      -((a:ℝ)*(a-1))/(4*(u-j)) ≤ log (tilt u a) ∧
       log (tilt u a) ≤ -((a:ℝ)*(a-1))/(4*u) from H j le_rfl
  intro a
  induction a with
  | zero => intro _; simp [tilt_zero]
  | succ i ih =>
    intro ha
    have hij : i ≤ j := by omega
    have H := ih hij
    have K := step_bounds (u:=(u:ℝ)) (i:=(i:ℝ)) (j:=(j:ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast hij) J
    rw [tilt_step (by omega : i < u),log_mul (tilt_pos (by omega : i ≤ u)).ne' (by
      have I : (i:ℝ) < u := by exact_mod_cast (show i < u by omega)
      exact (div_pos (by linarith) (by linarith)).ne')]
    push_cast
    constructor
    · calc
        _ = -((i:ℝ)*(i-1))/(4*(u-j)) + -i/(2*(u-j)) := by field_simp [(sub_pos.mpr J).ne']; ring
        _ ≤ _ := add_le_add H.1 K.1
    · calc
        _ ≤ _ := add_le_add H.2 K.2
        _ = _ := by field_simp [hu.ne']; ring

private theorem sqrt_grows : Tendsto (fun u : ℕ => Real.sqrt (u:ℝ)) atTop atTop := by
  simpa [Real.sqrt_eq_rpow,Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop

private theorem relative_small (j : ℕ → ℕ) {x : ℝ}
    (hj : Tendsto (fun u => (j u:ℝ)/Real.sqrt (u:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun u => (j u:ℝ)/(u:ℝ)) atTop (𝓝 0) := by
  refine (hj.div_atTop sqrt_grows).congr' (Eventually.of_forall (fun u => ?_))
  rw [div_div,Real.mul_self_sqrt (Nat.cast_nonneg u)]

private theorem tilt_limit (j : ℕ → ℕ) {x : ℝ}
    (hj : Tendsto (fun u => (j u:ℝ)/Real.sqrt (u:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun u => tilt u (j u)) atTop (𝓝 (exp (-x^2/4))) := by
  let z := fun u : ℕ => (j u:ℝ)/Real.sqrt (u:ℝ)
  let a := fun u : ℕ => (1:ℝ)/Real.sqrt (u:ℝ)
  let r := fun u : ℕ => (j u:ℝ)/(u:ℝ)
  have hz : Tendsto z atTop (𝓝 x) := hj
  have ha : Tendsto a atTop (𝓝 0) := sqrt_grows.const_div_atTop 1
  have hr : Tendsto r atTop (𝓝 0) := relative_small j hj
  have hquad := hz.mul (hz.sub ha)
  have lower : Tendsto (fun u => -(z u*(z u-a u))/(4*(1-r u))) atTop (𝓝 (-x^2/4)) := by
    simpa [pow_two] using hquad.neg.div ((tendsto_const_nhds.sub hr).const_mul 4)
      (by norm_num : (4:ℝ)*(1-0)≠0)
  have upper : Tendsto (fun u => -(z u*(z u-a u))/4) atTop (𝓝 (-x^2/4)) := by
    simpa [pow_two] using hquad.neg.div_const 4
  have hgood : ∀ᶠ u : ℕ in atTop, 0<u ∧ j u<u := by
    filter_upwards [eventually_gt_atTop 0,hr.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with u hu h
    refine ⟨hu,?_⟩
    have h' := (div_lt_one (show (0:ℝ)<u by exact_mod_cast hu)).1 h
    exact_mod_cast h'
  have bounds : ∀ᶠ u : ℕ in atTop,
      -(z u*(z u-a u))/(4*(1-r u)) ≤ log (tilt u (j u)) ∧
      log (tilt u (j u)) ≤ -(z u*(z u-a u))/4 := by
    filter_upwards [hgood] with u hu
    obtain ⟨hu,hju⟩ := hu
    have U : 0<(u:ℝ) := by exact_mod_cast hu
    have J : (j u:ℝ)<u := by exact_mod_cast hju
    have S := Real.sqrt_pos.2 U
    have R : 1-(j u:ℝ)/(u:ℝ)≠0 := by
      apply ne_of_gt; rw [sub_pos,div_lt_one U]; exact J
    have E : z u*(z u-a u)=(j u:ℝ)*(j u-1)/(u:ℝ) := by
      dsimp [z,a]
      rw [←sub_div,div_mul_div_comm,Real.mul_self_sqrt U.le]
    rw [E]
    have e₁ : -((j u:ℝ)*(j u-1)/u)/(4*(1-r u)) = -((j u:ℝ)*(j u-1))/(4*(u-j u)) := by
      dsimp [r]; field_simp [U.ne',R,(sub_pos.mpr J).ne']; ring
    have e₂ : -((j u:ℝ)*(j u-1)/u)/4 = -((j u:ℝ)*(j u-1))/(4*u) := by ring
    rw [e₁,e₂]; exact log_tilt_bounds hju
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))
  exact (Real.continuous_exp.continuousAt.tendsto.comp hl).congr'
    (hgood.mono fun u h => Real.exp_log (tilt_pos h.2.le))

/-- Actual probability of the atom R=j+2k. -/
def radialMass (k u j : ℕ) : ℝ := (Nat.card (Atom k u j):ℝ)/(population k u:ℝ)

private theorem catalan_step (n : ℕ) :
    (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ n)
  have e := Nat.succ_mul_centralBinom_succ n
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at e
  simp only [Nat.succ_eq_add_one]
  linear_combination e

private theorem population_step (k u : ℕ) :
    (k+2)*population (k+1) u = 2*(2*(k+u)+1)*population k u := by
  have H := Nat.succ_mul_choose_eq (k+u+1) (k+1)
  simp only [Nat.succ_eq_add_one] at H
  have K := catalan_step (k+u)
  unfold population
  rw [show k+1+u=k+u+1 by omega]
  linear_combination (catalan (k+u+1))*H.symm + ((k+u+1).choose (k+1))*K

private theorem binom_step (k j : ℕ) :
    (2*k+2)*(2*k+1)*(2*(k+1)+j).choose j =
      (j+2*k+2)*(j+2*k+1)*(2*k+j).choose j := by
  have a := Nat.choose_mul_succ_eq (2*k+j) j
  have b := Nat.choose_mul_succ_eq (2*k+j+1) j
  rw [show 2*k+j+1-j=2*k+1 by omega] at a
  rw [show 2*k+j+1+1-j=2*k+2 by omega] at b
  rw [show 2*(k+1)+j=2*k+j+1+1 by omega]
  linear_combination (j+2*k+2)*a.symm + (2*k+1)*b.symm

/-- Adding one mark while holding the number of unmarked leaves and the
unary count fixed yields a particularly simple probability ratio. -/
theorem radial_step (k u j : ℕ) :
    radialMass (k+1) u j = radialMass k u j *
     (((j:ℝ)+2*k+2)*((j:ℝ)+2*k+1)/((2*k+2)*(2*(k+u)+1))) := by
  have pop := congrArg (Nat.cast : ℕ → ℝ) (population_step k u)
  have cat := congrArg (Nat.cast : ℕ → ℝ) (catalan_step k)
  have bin := congrArg (Nat.cast : ℕ → ℝ) (binom_step k j)
  push_cast at pop cat bin
  have hp0 : (population k u:ℝ) ≠ 0 := by exact_mod_cast (population_pos k u).ne'
  have hp1 : (population (k+1) u:ℝ) ≠ 0 := by exact_mod_cast (population_pos (k+1) u).ne'
  have c : (catalan (k+1):ℝ) = 2*(2*k+1)*(catalan k:ℝ)/(k+2) := by
    apply (eq_div_iff (by positivity)).2; linarith only [cat]
  have p : (population (k+1) u:ℝ) = 2*(2*((k:ℝ)+u)+1)*(population k u:ℝ)/(k+2) := by
    apply (eq_div_iff (by positivity)).2; linarith only [pop]
  have b : ((2*(k+1)+j).choose j:ℝ) = ((j:ℝ)+2*k+2)*((j:ℝ)+2*k+1)*((2*k+j).choose j:ℝ)/
      ((2*k+2)*(2*k+1)) := by
    apply (eq_div_iff (by positivity)).2; linarith only [bin]
  simp only [radialMass,atom_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,c,p,b]
  field_simp
  ring

private theorem radial_zero {u j : ℕ} (hj : 0<j) (hu : j≤u) :
    radialMass 0 u j = tilt u j * ((j:ℝ)/(2*u-j)) := by
  have hc : population 0 u=u.centralBinom := by
    simp [population,←succ_mul_catalan_eq_centralBinom,mul_comm]
  have e := congrArg (Nat.cast : ℕ → ℝ) (atom_closed 0 hj hu)
  simp only [catalan_zero,Nat.mul_zero,Nat.zero_mul,zero_add,Nat.choose_self,one_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_sub (by omega : j≤2*u)] at e
  have H : (j:ℝ)≤u := by exact_mod_cast hu
  have J : (0:ℝ)<j := by exact_mod_cast hj
  have D : 0<2*(u:ℝ)-j := by linarith
  have A : (Nat.card (Atom 0 u j):ℝ) = (2:ℝ)^j*((j:ℝ)*((2*u-j).choose u:ℝ))/(2*u-j) := by
    apply (eq_div_iff D.ne').2; linarith only [e]
  rw [radialMass,hc,A,tilt]; ring

/-- The density of twice the square root of Gamma(k+1, rate 1), at x>0. -/
def radialDensity (k : ℕ) (x : ℝ) : ℝ :=
    x^(2*k+1)*exp (-x^2/4)/(2*4^k*(k.factorial:ℝ))

private theorem step_limit (k : ℕ) (j : ℕ → ℕ) {x : ℝ}
    (hj : Tendsto (fun u => (j u:ℝ)/Real.sqrt (u:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun u : ℕ => (((j u:ℝ)+2*k+2)*((j u:ℝ)+2*k+1)/
      ((2*k+2)*(2*(k+u)+1)))) atTop (𝓝 (x^2/(4*(k+1)))) := by
  have offset (a : ℝ) : Tendsto (fun u : ℕ => ((j u:ℝ)+a)/Real.sqrt (u:ℝ)) atTop (𝓝 x) := by
    simpa [add_div] using hj.add (sqrt_grows.const_div_atTop a)
  have den : Tendsto (fun u : ℕ => (2:ℝ)+(2*k+1)/u) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (2*k+1:ℝ))
  have hh := ((offset (2*k+2)).mul (offset (2*k+1))).div (den.const_mul (2*k+2:ℝ)) (by positivity)
  have HH := hh.congr' (f₂:=fun u : ℕ => (((j u:ℝ)+2*k+2)*((j u:ℝ)+2*k+1)/
      ((2*k+2)*(2*(k+u)+1)))) ?_
  · convert HH using 2; ring
  · filter_upwards [eventually_gt_atTop 0] with u U
    have hU : 0<(u:ℝ) := by exact_mod_cast U
    dsimp
    rw [div_mul_div_comm,Real.mul_self_sqrt hU.le]
    have E : (2:ℝ)+(2*k+1)/u=(2*(k+u)+1)/(u:ℝ) := by field_simp;ring
    rw [E]; field_simp;ring

private theorem radial_local_u (k : ℕ) (j : ℕ → ℕ) {x : ℝ} (hx : 0<x)
    (hj : Tendsto (fun u => (j u:ℝ)/Real.sqrt (u:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun u : ℕ => Real.sqrt (u:ℝ)*radialMass k u (j u)) atTop (𝓝 (radialDensity k x)) := by
  induction k with
  | zero =>
    have hr := relative_small j hj
    have ht := tilt_limit j hj
    have den : Tendsto (fun u : ℕ => (2:ℝ)-(j u:ℝ)/u) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hr
    have hbase := ht.mul (hj.div den (by norm_num))
    have H := hbase.congr' (f₂:=fun u : ℕ => Real.sqrt (u:ℝ)*radialMass 0 u (j u)) ?_
    · convert H using 2
      simp [radialDensity]; ring
    · filter_upwards [eventually_gt_atTop 0,hj.eventually (Ioi_mem_nhds hx),
        hr.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hp hr'
      have hU : 0<(u:ℝ) := by exact_mod_cast hu
      have S := Real.sqrt_pos.2 hU
      have hJ : 0<j u := by
        have p : 0 < (j u:ℝ) / Real.sqrt u := hp
        by_contra hn
        have h0 : j u=0 := Nat.eq_zero_of_not_pos hn
        simp [h0] at p
      have jr : (j u:ℝ)/(u:ℝ)<1 := hr'
      have ju : j u<u := by exact_mod_cast ((div_lt_one hU).1 jr)
      change tilt u (j u)*(((j u:ℝ)/Real.sqrt u)/(2-j u/u))=_
      rw [radial_zero hJ ju.le]
      have E : (2:ℝ)-(j u:ℝ)/u=(2*u-j u)/(u:ℝ) := by field_simp
      rw [E]
      have D : (2:ℝ)*u-j u≠0 := by
        have := (div_lt_one hU).1 jr
        linarith
      field_simp [S.ne',hU.ne',D]
      ring_nf
      rw [Real.sq_sqrt hU.le]; ring
  | succ k ih =>
    have H := ih.mul (step_limit k j hj)
    have e (u : ℕ) : Real.sqrt (u:ℝ)*radialMass k u (j u)*
        (((j u:ℝ)+2*k+2)*((j u:ℝ)+2*k+1)/((2*k+2)*(2*(k+u)+1))) =
        Real.sqrt (u:ℝ)*radialMass (k+1) u (j u) := by rw [radial_step]; ring
    have E : radialDensity k x * (x^2/(4*(k+1))) = radialDensity (k+1) x := by
      simp only [radialDensity,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,pow_succ]
      have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp
      ring
    rw [← E]
    exact H.congr' (Eventually.of_forall e)

/-- Local limit in the original number N=k+1+u of leaves. For every fixed
number of marks and every lattice sequence j/√N→x>0, the probability mass
of the actual union-size atom j+2k, multiplied by √N, tends to the reduced
CRT length density. No contour or weak-limit assumption enters. -/
theorem radial_local_limit (k : ℕ) (j : ℕ → ℕ) {x : ℝ} (hx : 0<x)
    (hj : Tendsto (fun u : ℕ => (j u:ℝ)/Real.sqrt (k+1+u:ℕ)) atTop (𝓝 x)) :
    Tendsto (fun u : ℕ => Real.sqrt (k+1+u:ℕ)*radialMass k u (j u)) atTop
      (𝓝 (radialDensity k x)) := by
  have hratio : Tendsto (fun u : ℕ => Real.sqrt (k+1+u:ℕ)/Real.sqrt (u:ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun u : ℕ => (k+1:ℝ)/u+1) atTop (𝓝 1) := by
      simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (k+1:ℝ)).add_const 1
    have HH := Real.continuous_sqrt.continuousAt.tendsto.comp hh
    have H := HH.congr' (f₂:=fun u : ℕ => Real.sqrt (k+1+u:ℕ)/Real.sqrt (u:ℝ)) ?_
    · simpa using H
    · filter_upwards [eventually_gt_atTop 0] with u hu
      have h : 0<(u:ℝ) := by exact_mod_cast hu
      change Real.sqrt ((k+1:ℝ)/u+1)=_
      rw [←Real.sqrt_div (by positivity),Nat.cast_add,Nat.cast_add,Nat.cast_one]
      congr 1
      field_simp
  have JU := hj.mul hratio
  have JU' : Tendsto (fun u : ℕ => (j u:ℝ)/Real.sqrt (u:ℝ)) atTop (𝓝 x) := by
    rw [mul_one] at JU
    apply JU.congr' (Eventually.of_forall (fun u => ?_))
    dsimp
    rw [div_mul_div_cancel₀ (by positivity)]
  have H := hratio.mul (radial_local_u k j hx JU')
  simp only [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hs : Real.sqrt (u:ℝ)≠0 := (Real.sqrt_pos.2 (by exact_mod_cast hu)).ne'
  field_simp; ring

theorem radialMass_eq_singleton (k u j : ℕ) :
    (unionLaw k u : Measure ℝ).real {((j+2*k:ℕ):ℝ)/Real.sqrt (k+1+u:ℕ)} =
      radialMass k u j := by
  let s : Set (SampleSpace k u) := normalized ⁻¹' {((j+2*k:ℕ):ℝ)/Real.sqrt (k+1+u:ℕ)}
  have hpos : Real.sqrt (k+1+u:ℕ) ≠ 0 := by positivity
  have h (p : SampleSpace k u) : p∈s ↔ p.val.unionSize=j+2*k := by
    change ((p.val.unionSize:ℝ)/_ = ((j+2*k:ℕ):ℝ)/_) ↔ _
    rw [div_left_inj' hpos,Nat.cast_inj]
  let e : s ≃ Atom k u j := {
    toFun a := ⟨a.val.val,a.val.2.2,a.val.2.1,(h a.val).mp a.2⟩
    invFun a := ⟨⟨a.val,a.2.2.1,a.2.1⟩,(h _).mpr a.2.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [measureReal_def,unionLaw,ProbabilityMeasure.map_apply' _ _ (measurableSet_singleton _)]
  letI : Fintype s := Fintype.ofFinite _
  change ((PMF.uniformOfFintype (SampleSpace k u)).toMeasure s).toReal = _
  rw [PMF.toMeasure_uniformOfFintype_apply s (Set.toFinite s).measurableSet,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,←Nat.card_eq_fintype_card,Nat.card_congr e,population_count,radialMass]

/-- The local limit stated directly for singletons of the normalized
uniform Catalan-tree probability measure. -/
theorem radial_local_probability (k : ℕ) (j : ℕ → ℕ) {x : ℝ} (hx : 0<x)
    (hj : Tendsto (fun u : ℕ => (j u:ℝ)/Real.sqrt (k+1+u:ℕ)) atTop (𝓝 x)) :
    Tendsto (fun u : ℕ => Real.sqrt (k+1+u:ℕ) *
      (unionLaw k u:Measure ℝ).real {((j u+2*k:ℕ):ℝ)/Real.sqrt (k+1+u:ℕ)}) atTop
      (𝓝 (radialDensity k x)) := by
  simpa only [radialMass_eq_singleton] using radial_local_limit k j hx hj

end
end Research.MultiMarked
