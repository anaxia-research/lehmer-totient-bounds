/-!
# Arithmetic for Lehmer's problem for ideals

Finite checks and elementary lemmas behind the statements on ideals:
the companion condition in characteristic two, the `2`-adic size of
`3^k + 1`, the one-prime Lehmer condition `(p-1)^k ∣ p^k - 1`, and the
doubling recursion behind the uniform norm bound.
-/

namespace LehmerTotientBounds

/-- `3^k mod 8` is `1` or `3`, so `8 ∤ 3^k + 1`: `ν₂(3^k+1) ≤ 2` for every `k`. -/
theorem three_pow_mod_eight (k : Nat) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem eight_not_dvd_three_pow_add_one (k : Nat) : (3 ^ k + 1) % 8 ≠ 0 := by
  rcases three_pow_mod_eight k with h | h <;> omega

/-- Hence `2^k ∣ 3^k + 1` only for `k ≤ 2`; in fact for `k = 1` only. -/
theorem companion_one_prime_three (k : Nat) (hk : 2 ≤ k) : (3 ^ k + 1) % 2 ^ k ≠ 0 := by
  intro h
  by_cases hk3 : 3 ≤ k
  · have h8 : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk3
    have hd : 2 ^ k ∣ 3 ^ k + 1 := Nat.dvd_of_mod_eq_zero h
    exact eight_not_dvd_three_pow_add_one k (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 hd))
  · have : k = 2 := by omega
    subst this; revert h; decide

/-- Companion multisets of powers of `2` built from norms `2` and `4`:
`3^c ∣ 2^(t+2c) + 1` exactly when `t` is odd and `3^(c-1) ∣ t + 2c`
(checked for `t < 40`, `1 ≤ c ≤ 8`). -/
theorem char_two_companion_check :
    ∀ t, t < 40 → ∀ c, c < 9 → 1 ≤ c →
      ((2 ^ (t + 2 * c) + 1) % 3 ^ c = 0 ↔ (t % 2 = 1 ∧ (t + 2 * c) % 3 ^ (c - 1) = 0)) := by
  decide

/-- `(p-1)^k ∣ p^k - 1` with `k ≥ 2` and `p` odd, `3 ≤ p < 60`, `k < 16`,
happens only for `p = 3` and `k ∈ {2, 4}`. -/
theorem one_prime_lehmer_check :
    ∀ p, p < 60 → ∀ k, k < 16 → (3 ≤ p ∧ p % 2 = 1 ∧ 2 ≤ k) →
      ((p ^ k - 1) % (p - 1) ^ k = 0 ↔ (p = 3 ∧ (k = 2 ∨ k = 4))) := by
  decide

/-- The doubling recursion: `A₁ ≤ T` and `A_{j+1} ≤ T A_j²` give `A_j ≤ T^(2^j - 1)`. -/
theorem doubling (T : Nat) (A : Nat → Nat) (h1 : A 1 ≤ T)
    (hstep : ∀ j, 1 ≤ j → A (j + 1) ≤ T * A j * A j) :
    ∀ j, 1 ≤ j → A j ≤ T ^ (2 ^ j - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using h1
    · have ih' := ih hpos
      have hs := hstep j hpos
      have e : 2 ^ (j + 1) - 1 = 1 + (2 ^ j - 1) + (2 ^ j - 1) := by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        have : 2 ^ j ≥ 1 := Nat.one_le_two_pow
        omega
      rw [e, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      calc A (j + 1) ≤ T * A j * A j := hs
        _ ≤ T * T ^ (2 ^ j - 1) * T ^ (2 ^ j - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left T ih') ih'

end LehmerTotientBounds
