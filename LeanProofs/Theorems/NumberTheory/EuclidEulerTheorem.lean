import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors

set_option linter.style.header false

def sum_of_divisors (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem euclid_euler (n : ℕ) (he : Even n) (hpos : n > 0) :
  sum_of_divisors n = 2*n ↔ ∃ p : ℕ, n = 2^(p - 1)*(2^p - 1)
  ∧ Nat.Prime (2^p - 1) := by
  constructor
  · -- Euler
    sorry
  · -- Euclid
    intro h
    rcases h with ⟨p, b, c⟩
    rw [b]
    have coprime : Nat.Coprime (2^(p - 1)) (2^p - 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      apply Nat.Prime.odd_of_ne_two
      · exact c
      by_contra h_eq
      have h1 : 2^p = 3 := by omega
      have h2 : p = 0 ∨ p = 1 ∨ p ≥ 2 := by omega
      rcases h2 with h3 | h4 | h5
      · rw [h3] at h1
        omega
      · rw [h4] at h1
        omega
      · have h6 : 2^p ≥ 2^2 := Nat.pow_le_pow_right (by omega) h5
        rw [h1] at h6
        omega
    have hm : sum_of_divisors (2^(p - 1)*(2^p - 1)) =
    sum_of_divisors (2^(p - 1)) * sum_of_divisors (2^p - 1)
    := by
      unfold sum_of_divisors
      exact Nat.Coprime.sum_divisors_mul coprime
    rw [hm]
    have hx : sum_of_divisors (2^(p - 1)) = ∑ i ∈ Finset.range (p - 1 + 1), 2^i := by
      unfold sum_of_divisors
      exact Nat.sum_divisors_prime_pow Nat.prime_two
    have hs : ∑ i ∈ Finset.range (p - 1 + 1), 2^i = 2^(p - 1 + 1) - 1 := by

    sorry
