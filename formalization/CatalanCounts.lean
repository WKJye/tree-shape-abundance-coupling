import CatalanGap
import Mathlib.Combinatorics.Enumerative.Catalan

noncomputable section
open Real Finset Set
open scoped BigOperators
namespace Research.CatalanGap
open Research.Catalan

abbrev Level (m : ℕ) := {t : Tree // t.leaves=m+1}

private theorem npos (t : Tree) : 0<t.leaves := by induction t <;> simp_all [Tree.leaves]

private theorem oneleaf_iff (t : Tree) (h : t.leaves=1) : t=.leaf := by
  cases t with
  | leaf => rfl
  | branch a b => have ha := npos a; have hb := npos b; change a.leaves+b.leaves=1 at h; omega

instance levelFinite : (m : ℕ)→Fintype (Level m)
  | 0 => Fintype.ofList [⟨.leaf,rfl⟩] (by intro t; simp only [List.mem_singleton]; exact Subtype.ext (oneleaf_iff _ t.property))
  | m+1 => (inferInstance : Fintype (Samples m))

def makeBranch (m : ℕ)
    (ab : Σ i : Fin (m+1), Level i × Level (m-i)) : Level (m+1) :=
  ⟨.branch ab.2.1 ab.2.2,by
    change ab.2.1.val.leaves + ab.2.2.val.leaves = _
    rw [ab.2.1.property,ab.2.2.property]; have hi := ab.1.isLt; omega⟩

theorem makeBranch_bijective (m : ℕ) : Function.Bijective (makeBranch m) := by
  constructor
  · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq
    have beq := congrArg Subtype.val eq
    change Tree.branch a.val b.val = Tree.branch c.val d.val at beq
    obtain ⟨ac,bd⟩ := Tree.branch.inj beq
    have eqi : i=j := by
      apply Fin.ext
      have en := congrArg Tree.leaves ac
      rw [a.property,c.property] at en; omega
    subst j
    have u : a=c := Subtype.ext ac
    have v : b=d := Subtype.ext bd
    simp [u,v]
  · rintro ⟨u,h⟩
    cases u with
    | leaf => simp [Tree.leaves] at h
    | branch a b =>
      change a.leaves+b.leaves=m+1+1 at h
      have ap := npos a; have bp := npos b
      let i : Fin (m+1) := ⟨a.leaves-1,by omega⟩
      exact ⟨⟨i,⟨a,by dsimp [i]; omega⟩,⟨b,by dsimp [i]; omega⟩⟩,rfl⟩

/-- Each root decomposition is counted once, including the two possible child
orders when the subtrees are distinguishable. -/
def countWeight (B m : ℕ) := ∑ u : Level m, B^(path u.val)

theorem zeroFamily (f : Level 0→ℕ) :
    (∑ u:Level 0,f u)=f ⟨.leaf,rfl⟩ := by
  have hs : (univ : Finset (Level 0))={⟨.leaf,rfl⟩} := by
    ext u
    simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    exact (show u = (⟨.leaf,rfl⟩ : Level 0) from Subtype.ext (oneleaf_iff _ u.property))
  rw [hs,sum_singleton]

@[simp] theorem countWeight_zero (B : ℕ) : countWeight B 0=1 := by
  unfold countWeight; rw [zeroFamily]; simp [path]

theorem countWeight_succ (B m : ℕ) :
    countWeight B (m+1)=B^(m+2)*
      ∑ i : Fin (m+1),countWeight B i * countWeight B (m-i) := by
  let eqv := Equiv.ofBijective (makeBranch m) (makeBranch_bijective m)
  unfold countWeight
  rw [← Equiv.sum_comp eqv]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change B^(path a.val+path b.val+a.val.leaves+b.val.leaves)=_
  have E : a.val.leaves+b.val.leaves=m+2 := by rw [a.property,b.property]; have := i.isLt; omega
  rw [Nat.add_assoc (path a.val+path b.val), E, pow_add, pow_add]
  ring

theorem level_count (m : ℕ) : Fintype.card (Level m)=catalan m := by
  have eq' : ∀ t, countWeight 1 t=Fintype.card (Level t) := by intro t; simp [countWeight]
  rw [←eq']
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [countWeight_succ]
      simp only [one_pow,one_mul]
      rw [catalan_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i i.isLt,ih (m-i) (by omega)]

end Research.CatalanGap
