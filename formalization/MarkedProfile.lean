import MarkedSeries
noncomputable section
open Finset PowerSeries
namespace Research.MarkedProfile
open Research.Catalan Research.CatalanGap Research.MarkedSeries

private theorem shift (t:Tree) (j:ℕ) : t.depths (j+1)=(t.depths j).map Nat.succ := by
  induction t generalizing j with
  | leaf => simp [Tree.depths]
  | branch a b ia ib => simp [Tree.depths,ia (j+1),ib (j+1)]

def profile (t:Tree) (d:ℕ) := (t.depths 0).count d

theorem branch_succ (a b:Tree) (d:ℕ) :
    profile (.branch a b) (d+1)=profile a d+profile b d := by
  simp only [profile,Tree.depths,List.count_append,shift]
  rw [List.count_map_of_injective _ _ Nat.succ_injective, List.count_map_of_injective _ _ Nat.succ_injective]

theorem branch_zero (a b:Tree) : profile (.branch a b) 0=0 := by
  simp [profile,Tree.depths,shift,List.count_eq_zero]

def marked (m d:ℕ) : ℕ := ∑ t:Level m, profile t.val d

theorem marked_zero (d:ℕ) : marked 0 d = if d=0 then 1 else 0 := by
  cases d <;> simp [marked,zeroFamily,profile,Tree.depths,List.count_cons]

theorem marked_succ_zero (m:ℕ) : marked (m+1) 0=0 := by
  apply sum_eq_zero
  rintro ⟨t,h⟩ _
  cases t with
  | leaf => simp [Tree.leaves] at h
  | branch a b => exact branch_zero _ _

theorem marked_step (m d:ℕ) :
    marked (m+1) (d+1)=2*∑ i:Fin (m+1), (catalan i)*marked (m-i) d := by
  let e := Equiv.ofBijective (makeBranch m) (makeBranch_bijective m)
  unfold marked
  rw [←Equiv.sum_comp e,Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  change (∑ i:Fin (m+1),∑ a:Level i,∑ b:Level (m-i),profile (.branch a.val b.val) (d+1))=_
  simp only [branch_succ,Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,level_count]
  simp_rw [←Finset.mul_sum]
  change (∑ i:Fin (m+1),catalan (m-i)*marked i d)+(∑ i:Fin (m+1),catalan i*marked (m-i) d)=_
  have r := Equiv.sum_comp (Fin.revPerm (n:=m+1)) (fun i:Fin (m+1)=>catalan i * marked (m-i) d)
  have heq (i:Fin (m+1)) : ((Fin.revPerm i):ℕ)=m-i := by change m+1-(i+1)=m-(i:ℕ); omega
  simp_rw [heq] at r
  have hh (i:Fin (m+1)) : m-(m-i)=i := by have:=i.isLt;omega
  simp_rw [hh] at r
  rw [r,two_mul]; rfl

theorem coefficients (m d:ℕ) : (marked m d:ℝ)=coeff ℝ m (A^d) := by
  induction d generalizing m with
  | zero =>
    cases m <;> simp [marked_zero,marked_succ_zero,coeff_one]
  | succ d ih =>
    cases m with
    | zero =>
      rw [marked_zero,if_neg (by omega),Nat.cast_zero]
      simpa using (vanish (d+1) 0 (by omega) 1).symm
    | succ m =>
      rw [pow_succ',show A*A^d=X*((C₀*A^d)+(C₀*A^d)) by unfold A; ring,
        coeff_succ_X_mul,map_add,←two_mul,coeff_mul,marked_step,Nat.cast_mul,Nat.cast_ofNat]
      congr 1
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff ℝ x C₀*coeff ℝ y (A^d)) m,
        Finset.sum_range]
      push_cast
      apply sum_congr rfl
      intro i _
      rw [ih (m-i)]
      simp [C₀,coeff_mk]
end Research.MarkedProfile
