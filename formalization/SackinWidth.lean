import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Research.SackinWidth

/-- Every occupied positive depth has at most W leaves, a consequence of width W. -/
theorem width_sackin {n W : ℕ} (d : Fin n → ℕ) (hp : ∀ i, 0 < d i)
    (hw : ∀ k, (univ.filter (fun i => d i = k)).card ≤ W) :
    n * (n+1) ≤ 2 * W * ∑ i, d i := by
  classical
  have hcount (j : Fin n) :
      (∑ i : Fin n, if d i ≤ d j then 1 else 0) ≤ W * d j := by
    let s := univ.filter fun i => d i ≤ d j
    have ha : s.card = ∑ k ∈ Icc 1 (d j), (s.filter (fun i => d i = k)).card :=
      card_eq_sum_card_fiberwise (f := d) (fun i hi => mem_Icc.mpr ⟨hp i,(mem_filter.mp hi).2⟩)
    have hb (k : ℕ) : (s.filter (fun i => d i = k)).card ≤ W :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hw k)
    calc
      _ = s.card := by simp only [s, sum_boole, Nat.cast_id]
      _ = _ := ha
      _ ≤ ∑ _k ∈ Icc 1 (d j), W := sum_le_sum (fun k _ => hb k)
      _ = _ := by simp [Nat.card_Icc, mul_comm]
  let f : Fin n → Fin n → ℕ := fun i j => if d i ≤ d j then 1 else 0
  have pair (i j : Fin n) : 1 + (if i=j then 1 else 0) ≤ f i j + f j i := by
    unfold f
    by_cases h : i=j
    · subst j; simp
    · simp [h]
      split_ifs <;> omega
  have a : (∑ i : Fin n, ∑ j : Fin n, (1 + (if i=j then 1 else 0))) ≤
      ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => pair i j))
  have b : (∑ j : Fin n, ∑ i : Fin n, f i j) ≤ W * ∑ i, d i := by
    rw [mul_sum]
    exact sum_le_sum (fun j _ => hcount j)
  have sw : (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ j : Fin n, ∑ i : Fin n, f i j := sum_comm
  simp only [sum_add_distrib] at a
  have a' : n*n+n ≤ (∑ i, ∑ j, f i j) + (∑ j, ∑ i, f i j) := by simpa using a
  rw [sw] at a'
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Real-variable normalization used in all inverse-moment bounds. -/
theorem inverse_le_width {n W : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (hp : ∀ i, 0 < d i)
    (hw : ∀ k, (univ.filter (fun i => d i = k)).card ≤ W) :
    (↑n * Real.sqrt n) / (↑(∑ i, d i) : ℝ) ≤ 2 * ↑W / Real.sqrt n := by
  have hs : 0 < ∑ i, d i := by
    have := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ (⟨0,hn⟩ : Fin n))
    exact lt_of_lt_of_le (hp _) this
  have ha : (n : ℝ) * (n+1) ≤ 2 * W * (↑(∑ i, d i) : ℝ) := by
    exact_mod_cast width_sackin d hp hw
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_div_iff₀ (by exact_mod_cast hs) hr]
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
end Research.SackinWidth
