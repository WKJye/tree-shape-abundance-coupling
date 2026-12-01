import Catalan
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

noncomputable section
open Real Finset Set
open scoped BigOperators
namespace Research.CatalanGap
open Research.Catalan

def path : Tree → ℕ
  | .leaf => 0
  | .branch a b => path a+path b+a.leaves+b.leaves

theorem sum_depths (t : Tree) (j : ℕ) : (t.depths j).sum=path t+j*t.leaves := by
  induction t generalizing j with
  | leaf => simp [Tree.depths,path,Tree.leaves]
  | branch a b ia ib => simp [path,Tree.depths,Tree.leaves,ia,ib]; ring

theorem real_sackin {n : ℕ} (t : Samples n) : sackin t=path t.1 := by
  have e : (List.ofFn (depth t))=t.1.depths 0 := by
    apply List.ext_getElem
    · simp [depth_length,t.2]
    · intro i h1 h2; rw [List.getElem_ofFn]; rfl
  have sum : (List.ofFn (depth t)).sum=∑ i, depth t i := List.sum_ofFn
  unfold sackin; rw [← sum, e,sum_depths]; simp

private def h (x : ℝ) := x*log x
theorem binary_entropy {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    h (x+y)≤h x+h y+(x+y)*log 2 := by
  have mid := Real.convexOn_mul_log.2 hx.le hy.le
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at mid
  have E : (1/2:ℝ)*x+1/2*y=(x+y)/2 := by ring
  rw [E,log_div (add_pos hx hy).ne' (by norm_num)] at mid
  dsimp [h]; linarith

theorem kraft_lower (t : Tree) : (t.leaves:ℝ)*log t.leaves ≤ (path t:ℝ)*log 2 := by
  have positive (u : Tree) : 0<u.leaves := by
    induction u <;> simp_all [Tree.leaves]
  induction t with
  | leaf => simp [path,Tree.leaves]
  | branch a b ia ib =>
    have q := binary_entropy (show 0<(a.leaves:ℝ) by exact_mod_cast positive a)
      (show 0<(b.leaves:ℝ) by exact_mod_cast positive b)
    unfold h at q; simp only [path,Tree.leaves,Nat.cast_add]
    linarith

def avg {α : Type*} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

theorem avg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_pos {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} (h : ∀ i,0<f i) :
    0<avg f := div_pos (sum_pos (fun i _ => h i) univ_nonempty) (by exact_mod_cast Fintype.card_pos)

theorem avg_sq_nonneg {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ)
    (hx : ∀ i, 0<X i) :
    (avg X)⁻¹ ≤ avg (fun i => (X i)⁻¹) := by
  have positive := avg_pos hx
  have c : (0:ℝ)<Fintype.card α := by exact_mod_cast Fintype.card_pos
  have term (i : α) : 0 ≤ X i-2*avg X+(avg X)^2*(X i)⁻¹ := by
    have q := div_nonneg (sq_nonneg (X i-avg X)) (hx i).le
    convert q using 1
    field_simp [(hx i).ne']; ring
  have S := sum_nonneg (s:=univ) (fun i _ => term i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at S
  have s1 : (∑ i,X i)=avg X*(Fintype.card α:ℝ) := by
    dsimp [avg]; field_simp
  have s2 : (∑ i,(X i)⁻¹)=avg (fun i => (X i)⁻¹)*(Fintype.card α:ℝ) := by
    dsimp [avg]; field_simp
  rw [s1,s2] at S
  rw [inv_le_comm₀ positive (avg_pos (fun i => inv_pos.mpr (hx i)))]
  rw [inv_le_iff_one_le_mul₀ (avg_pos (fun i => inv_pos.mpr (hx i)))]
  by_contra! hh
  nlinarith only [S, mul_pos (mul_pos positive c) (sub_pos.mpr hh)]

def L (n : ℕ) : ℝ := (log n /log 2)/sqrt n
def gap (n : ℕ) : ℝ :=
  L (n+2)*(avg (fun t : Samples n => (normS t)⁻¹)-(avg (normS (n:=n)))⁻¹)

theorem norm_lower {n : ℕ} (t : Samples n) : L (n+2)≤normS t := by
  have N : 0<((n+2:ℕ):ℝ) := by positivity
  have sq := Real.sqrt_pos.mpr N
  have c := Real.log_pos (by norm_num : (1:ℝ)<2)
  have H := kraft_lower t.val
  rw [←real_sackin t,t.property] at H
  unfold L normS
  rw [div_le_div_iff₀ sq (mul_pos N sq)]
  rw [div_mul_eq_mul_div,div_le_iff₀ c]
  nlinarith only [mul_le_mul_of_nonneg_right H sq.le]

theorem gap_nonneg (n : ℕ) : 0≤ gap n := by
  have ll : 0<L (n+2) := by
    unfold L; apply div_pos (div_pos (log_pos (by exact_mod_cast (show 1<n+2 by omega)))
      (log_pos (by norm_num))) (sqrt_pos.mpr (by positivity))
  exact mul_nonneg ll.le (sub_nonneg.mpr (avg_sq_nonneg _ (fun t => ll.trans_le (norm_lower t))))

/-- Rigorous bound using only the first four normalized raw moments.
The displayed functions are polynomials of degrees four and three. -/
theorem moment_certificate {α : Type*} [Fintype α] [Nonempty α] (X : α→ℝ)
    {l : ℝ} (hl : 0<l) (hs : ∀ i,l≤X i) (a b : ℝ) :
    l*(avg (fun i=>(X i)⁻¹)-(avg X)⁻¹) ≤
    avg (fun i => 1-2*a*X i+(a^2+2*b)*X i^2-2*a*b*X i^3+b^2*X i^4) +
    l*(avg (fun i => 2*a-(a^2+2*b)*X i+2*a*b*X i^2-b^2*X i^3)-(avg X)⁻¹) := by
  let p (x:ℝ) := 1-2*a*x+(a^2+2*b)*x^2-2*a*b*x^3+b^2*x^4
  let q (x:ℝ) := 2*a-(a^2+2*b)*x+2*a*b*x^2-b^2*x^3
  have pt (i:α) : l*(X i)⁻¹≤p (X i)+l*q (X i) := by
    apply (mul_le_mul_right (hl.trans_le (hs i))).mp
    rw [mul_assoc,inv_mul_cancel₀ (hl.trans_le (hs i)).ne',mul_one]
    have z:=mul_nonneg (sub_nonneg.mpr (hs i)) (sq_nonneg (1-a*X i+b*(X i)^2))
    dsimp [p,q]; nlinarith only [z]
  have hh := avg_mono pt
  simp only [avg, Finset.sum_add_distrib, ←Finset.mul_sum,add_div,mul_div_assoc] at hh
  change l*(_-_)≤avg (fun i=>p (X i))+l*(avg (fun i=>q (X i))-_)
  dsimp only [avg]; linarith only [hh]

end Research.CatalanGap
