import OMAStatements.S_oeis_a004257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a004257.main := by
  intro n hn
  have h (k : ℕ) (hk : 1 ≤ k) : (Nat.log 2 k : ℤ) = ⌊Real.logb 2 k⌋ := by
    have := Real.floor_logb_natCast (b := 2) (Nat.cast_nonneg k)
    push_cast at this
    simp [this]
  have e : Real.logb 2 ((n ^ 2 : ℕ) : ℝ) = 2 * Real.logb 2 n := by
    push_cast
    rw [Real.logb_pow]
    norm_num
  rw [h n hn, h (n ^ 2) (by nlinarith), e, OMA.S_oeis_a004257.a, round_eq]
  generalize Real.logb 2 n = x
  have := Int.floor_le x
  have := Int.lt_floor_add_one x
  rcases lt_or_ge x (⌊x⌋ + 1 / 2) with c | c
  · have : ⌊x + 1 / 2⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have : ⌊2 * x⌋ = 2 * ⌊x⌋ := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
  · have : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
