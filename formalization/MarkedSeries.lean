import CatalanCounts
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
open Finset PowerSeries
namespace Research.MarkedSeries
abbrev PS := PowerSeries ℝ
def C₀ : PS := PowerSeries.mk (fun n => (catalan n:ℝ))
def A : PS := X * (2*C₀)
def Y : PS := PowerSeries.mk (fun n => (4:ℝ)^n)
def U := (1-A)*Y

theorem cat_eq : C₀=1+X*(C₀*C₀) := by
  ext (n|n)
  · simp [C₀,coeff_zero_eq_constantCoeff,constantCoeff_mk]
  · rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_mul]
    rw [show coeff ℝ (n+1) C₀=(catalan (n+1):ℝ) by rw [C₀,coeff_mk],catalan_succ']
    simp only [Nat.cast_sum,Nat.cast_mul,C₀,coeff_mk]

theorem square : (1-A)^2=1-4*X := by
  have e := congrArg (fun p:PS => 4*X*p) cat_eq
  dsimp only at e; unfold A
  linear_combination -e

theorem geometric : (1-4*X)*Y=1 := by
  rw [show (1-4*X)*Y=Y-(X*Y+X*Y+X*Y+X*Y) by ring]
  ext (n|n)
  · simp [Y,coeff_zero_eq_constantCoeff,constantCoeff_mk]
  · simp [Y,coeff_succ_X_mul,coeff_mk,coeff_one,pow_succ]; ring

theorem Uinv : (1-A)*U=1 := by
  unfold U
  rw [←mul_assoc,←sq,square,geometric]

theorem UY : U*U=Y := by
  calc U*U=(1-A)*U*Y := by unfold U; ring
       _=Y := by rw [Uinv,one_mul]

theorem vanish (k n : ℕ) (h:n<k) (f : PS) : coeff ℝ n (A^k*f)=0 := by
  rw [A,mul_pow,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]

theorem sumG (k : ℕ) : (∑ d∈range k,A^d)=U-A^k*U := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ]
    linear_combination -A^k * Uinv

theorem sumD (k : ℕ) : (∑ d∈range k,((d:PS)+1)*A^d)=Y-A^k*((k:PS)*U+Y) := by
  have h : (1-A)*Y=U := rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]
    linear_combination -(↑k+1)*A^k*Uinv - A^k*h

theorem deriv_A : derivative ℝ A=2*U := by
  have h := congrArg (derivative ℝ) square
  rw [sq] at h
  have hd4 : derivative ℝ (4:PS)=0 := by change derivative ℝ (PowerSeries.C ℝ 4)=0; simp
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,hd4,
    derivative_X,smul_eq_mul,zero_sub,mul_one,mul_zero,add_zero] at h
  apply (mul_left_cancel₀ (show (2:PS)≠0 by intro h; have hh:=congrArg (PowerSeries.constantCoeff ℝ) h; change (2:ℝ)=0 at hh; norm_num at hh))
  linear_combination -U*h - 2*(derivative ℝ A)*Uinv

def harmonic (k:ℕ) : PS := ∑ d∈range k, PowerSeries.C ℝ ((d:ℝ)+1)⁻¹ * A^(d+1)

theorem derivH (k : ℕ) : derivative ℝ (harmonic k)=derivative ℝ A*(∑ d∈range k,A^d) := by
  unfold harmonic
  rw [map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  rw [Derivation.leibniz,derivative_C,smul_zero,add_zero,Derivation.leibniz_pow]
  simp only [smul_eq_mul,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_succ]
  have hd : (PowerSeries.C ℝ ((d:ℝ)+1)⁻¹)*((d:PS)+1)=1 := by
    rw [←map_natCast (PowerSeries.C ℝ) d,← map_one (PowerSeries.C ℝ),← map_add,←map_mul]
    rw [inv_mul_cancel₀ (by positivity), map_one]
  linear_combination (A^d*derivative ℝ A) * hd

theorem recip_coeff (m : ℕ) :
    (∑ d∈range (m+1), coeff ℝ (m+1) (A^(d+1))/((d:ℝ)+1)) =
      (4:ℝ)^(m+1)/(2*((m:ℝ)+1)) := by
  have h := congrArg (coeff ℝ m) (derivH (m+1))
  rw [sumG,deriv_A,show 2*U*(U-A^(m+1)*U)=2*Y-A^(m+1)*(2*Y) by rw [←UY];ring,
    map_sub,vanish _ _ (by omega),sub_zero,show 2*Y=Y+Y by ring,map_add,
    Y,coeff_mk,coeff_derivative,harmonic,map_sum] at h
  simp only [coeff_C_mul,←div_eq_inv_mul] at h
  rw [eq_div_iff (by positivity)]
  rw [pow_succ]
  linarith only [h]

theorem linear_coeff (m : ℕ) :
    (∑ d∈range (m+1),((d:ℝ)+1)*coeff ℝ m (A^d))=(4:ℝ)^m := by
  have h := congrArg (coeff ℝ m) (sumD (m+1))
  rw [map_sum,map_sub,vanish _ _ (by omega),sub_zero,Y,coeff_mk] at h
  convert h using 2 with d
  rw [←map_natCast (PowerSeries.C ℝ) d,← map_one (PowerSeries.C ℝ),←map_add,coeff_C_mul]
end Research.MarkedSeries
