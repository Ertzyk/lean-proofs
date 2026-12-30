import Mathlib

/-!
# Core tactics: exercises
-/

namespace CoreTactics

/-! ## 1. Glue: `intro`, `exact`, `apply`, `constructor`, `use`, `left` / `right`

- `intro h`       : goal `P → Q` becomes goal `Q`, and you get `h : P`. Same for `∀ x, ...`.
- `exact e`       : closes the goal if `e` has exactly the goal's type.
- `apply f`       : goal `Q` and `f : P → Q`; the goal becomes `P`.
- `constructor`   : splits `P ∧ Q` (or `P ↔ Q`) into two goals. Use `·` to focus each one.
- `use x`         : goal `∃ n, P n` becomes `P x` (and tries to close it automatically).
- `left`, `right` : choose which side of `P ∨ Q` to prove.
- `have h : T := e` (or `have h := e`) : adds a new hypothesis.
- `⟨a, b⟩` builds an `∧`; `h.1`, `h.2` take an `∧` apart.
-/

-- 1.1
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  exact ⟨hp, hq⟩

-- 1.2
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.right
  · exact h.left

-- 1.3
example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro h
  apply hqr
  apply hpq
  exact h

-- 1.4
example (P Q : Prop) (hq : Q) : P ∨ Q := by
  right
  exact hq

-- 1.5
example : ∃ n : ℕ, n * n = 49 := by
  use 7

-- 1.6
example (f : ℕ → ℕ) (hf : ∀ x, f x > x) : ∀ y, f (f y) > y := by
  intro y
  have h2 := hf (f y)
  have h3 := hf y
  omega


/-! ## 2. `rfl` and `decide`

- `rfl`    : closes `a = b` when both sides compute to the same thing.
- `decide` : closes a statement with finitely many cases by checking all of them.
Exercise 2.3 is a trap: try `rfl` first, see that it fails, then use a tactic from section 6.
(Reason: `Nat` addition is defined by recursion on the right argument, so `n + 0`
computes to `n`, but `0 + n` is stuck.)
-/

-- 2.1
example : 2 + 3 * 4 = 14 := by
  rfl

-- 2.2
example (n : ℕ) : n + 0 = n := by
  rfl

-- 2.3
example (n : ℕ) : 0 + n = n := by
  omega

-- 2.4
example : ∀ n < 20, n * n ≠ 50 := by
  decide

/-! ## 3. `norm_num`

- `norm_num` : proves numeric facts: arithmetic in ℕ ℤ ℚ ℝ, `≤`, `<`, `≠`, `∣`, `Nat.Prime`.
-/

-- 3.1
example : (2 : ℝ) ^ 10 = 1024 := by
  norm_num

-- 3.2
example : (3 : ℚ) / 4 - 1 / 12 = 2 / 3 := by
  norm_num

-- 3.3
example : Nat.Prime 1009 := by
  norm_num

-- 3.4
example : ¬ Nat.Prime 91 := by
  norm_num

-- 3.5
example : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

/-! ## 4. `ring` and `rw`

- `ring`        : proves an equality that holds in every commutative ring (pure algebra,
                  no hypotheses used).
- `rw [h]`      : with `h : a = b`, replaces `a` by `b` in the goal. `rw [← h]` goes right to left.
                  `rw [h1, h2]` does several rewrites. `rw [h] at h'` rewrites a hypothesis.
`ring` ignores hypotheses, so when you have one, `rw` it in first.
-/

-- 4.1
example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

-- 4.2
example (x : ℝ) : (x + 1) ^ 3 - (x - 1) ^ 3 = 6 * x ^ 2 + 2 := by
  ring

-- 4.3
example (a b c : ℝ) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c
      = (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  ring

-- 4.4
example (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) *
    (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  ring

-- 4.5
example (a b : ℝ) (h : a = 2 * b) : a ^ 2 - 4 * b ^ 2 = 0 := by
  rw[h]
  ring

-- 4.6
example (x y : ℝ) (h1 : x = y + 1) (h2 : y = 3) : x * y = 12 := by
  rw[h1, h2]
  norm_num

/-! ## 5. `simp`

- `simp`          : simplifies the goal with a big set of standard lemmas.
- `simp [h, foo]` : also uses your hypothesis `h` and lemma `foo`.
- `simp at h`     : simplifies a hypothesis instead.
- `simp?`         : same as `simp`, and prints which lemmas it used.
For sums `∑ i ∈ Finset.range n, f i`, the lemma `Finset.sum_range_succ` peels off the last term.
-/

-- 5.1
example (xs : List ℕ) : (xs ++ []).length = xs.length := by
  simp

-- 5.2
example (P : Prop) (hp : P) : P ∧ True := by
  simp only [and_true]
  exact hp

-- 5.3
example (f : ℕ → ℕ) (h : ∀ x, f x = x + 1) : f (f 0) = 2 := by
  have h0 := h 0
  have h1 := h 1
  simp only [zero_add] at h0
  simp only [Nat.reduceAdd] at h1
  rw [h0]
  exact h1

-- 5.4
example : ∑ i ∈ Finset.range 5, i ^ 2 = 30 := by
  simp only [Finset.sum_range_succ]
  simp

-- 5.5
example (a b : ℕ) (h : a + 0 = b * 1) : a = b := by
  simp only [add_zero, mul_one] at h
  exact h

/-! ## 6. `omega`

- `omega` : decides linear arithmetic over ℕ and ℤ (`+`, `-`, multiplication by constants,
            `/` and `%` by constants, `≤`, `<`, `=`, `≠`, `∧`, `∨`, `¬`). Uses all hypotheses.
It handles truncated ℕ subtraction correctly. It fails on `x * y` and on ℝ.
-/

-- 6.1
example (a b : ℕ) (h1 : a + b = 10) (h2 : a = b + 4) : a = 7 := by
  omega

-- 6.2
example (a b : ℕ) (h : a ≤ b) : b - a + a = b := by
  omega

-- 6.3
example (n : ℕ) (h : n % 4 = 3) : n % 2 = 1 := by
  omega

-- 6.4
example (x : ℤ) : 2 * x ≠ 7 := by
  omega

-- 6.5
example (n : ℕ) (h1 : n % 3 = 2) (h2 : n % 5 = 3) (h3 : n < 15) : n = 8 := by
  omega

/-! ## 7. `linarith`, `nlinarith`, `positivity`

- `linarith`        : proves linear (in)equalities over ordered fields like ℝ, ℚ from the
                      hypotheses.
- `nlinarith [t1, t2]` : like `linarith`, but also multiplies hypotheses together. Give it
                      helper facts, usually squares: `sq_nonneg (a - b) : 0 ≤ (a - b) ^ 2`.
- `positivity`      : proves goals `0 ≤ e` or `0 < e` by looking at the shape of `e`.
-/

-- 7.1
example (x y : ℝ) (h1 : x + y = 5) (h2 : x - y = 1) : x = 3 := by
  linarith

-- 7.2
example (a b c : ℝ) (hab : a < b) (hbc : b ≤ c) : a < c + 1 := by
  linarith

-- 7.3
example (x : ℝ) (h : 2 * x + 1 > 7) : x > 3 := by
  linarith

-- 7.4
example (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 + 1 := by
  positivity

-- 7.5
example (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

-- 7.6
example (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-! ## 8. `obtain` / `rcases`

These take hypotheses apart.
- `obtain ⟨a, b⟩ := h`   : `h : P ∧ Q` gives `a : P`, `b : Q`.
                          `h : ∃ x, P x` gives `a` (the witness) and `b : P a`.
- `rcases h with a | b`  : `h : P ∨ Q` makes two goals, one with `a : P`, one with `b : Q`.
- Writing `rfl` as a name (e.g. `obtain ⟨k, rfl⟩ := h` with `h : ∃ k, n = 2 * k`)
  substitutes `n := 2 * k` everywhere.
Definitions you need: `Even n ↔ ∃ r, n = r + r` and `Odd n ↔ ∃ k, n = 2 * k + 1`.
-/

-- 8.1
example (P Q : Prop) (h : P ∧ Q) : Q := by
  obtain ⟨a, b⟩ := h
  exact b

-- 8.2
example (P Q R : Prop) (h : P ∨ Q) (hpr : P → R) (hqr : Q → R) : R := by
  rcases h with a | b
  · apply hpr
    exact a
  · apply hqr
    exact b

-- 8.3
example (n : ℕ) (h : ∃ k, n = 2 * k) : ∃ m, n + 6 = 2 * m := by
  obtain ⟨a, rfl⟩ := h
  use a + 3
  omega

-- 8.4
example (a b : ℤ) (ha : Even a) (hb : Even b) : Even (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  use c + d
  ring

-- 8.5
example (a b : ℤ) (ha : Odd a) (hb : Odd b) : Even (a * b + 1) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  use 2*c*d + c + d + 1
  ring

/-! ## 9. `induction`

    induction n with
    | zero => ...          -- prove the statement for 0
    | succ k ih => ...     -- `ih` is the statement for k; prove it for k + 1

- To unfold a definition like `sumTo (k + 1)`, use `rw [sumTo]` or `simp [sumTo]`.
- Useful lemmas: `Finset.sum_range_succ`, `pow_succ : a ^ (n + 1) = a ^ n * a`,
  `dvd_add : a ∣ b → a ∣ c → a ∣ b + c`, `dvd_mul_right a b : a ∣ a * b`.
-/

def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

-- 9.1
example (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumTo, mul_add, ih]
    ring

-- 9.2
example (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- 9.3
example (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    linarith

-- 9.4
example (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k^3 + 2*k) + 3*(k^2 + k + 1) = (k + 1) ^ 3 + 2 * (k + 1) := by ring
    rw [← h1]
    apply dvd_add
    · exact ih
    · norm_num

/-! ## 10. `exact?` and `apply?`

- `exact?` : searches Mathlib for one lemma that closes the goal.
- `apply?` : searches for lemmas whose conclusion matches the goal; leaves side goals.
-/

-- 10.1
example (a b : ℕ) : a * b = b * a := by
  exact Nat.mul_comm a b

-- 10.2
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact Left.mul_nonneg ha hb

-- 10.3
example (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  exact Nat.dvd_trans hab hbc

-- 10.4
example (p : ℕ) (hp : p.Prime) (h : 2 < p) : Odd p := by
  exact (Nat.Prime.odd_iff hp).mpr h

-- 10.5
example (x : ℝ) (h : x * (x - 3) = 0) : x = 0 ∨ x = 3 := by
  have h2 : x = 0 ∨ x - 3 = 0 := by exact mul_eq_zero.mp h
  rcases h2 with a | b
  · left
    exact a
  · right
    linarith

/-! ## 11. Boss problems

Hints:
- 11.1: first prove `(x - 1) * (x + 1) = 0` with `have`, then use `mul_eq_zero`.
- 11.3: show `x + 1 / x - 2 = (x - 1) ^ 2 / x` (tactic `field_simp` clears denominators,
        it needs to know `x ≠ 0`, which it finds from `hx`), then `positivity`.
- 11.4: case split on `x % 4` (four cases, `omega` can prove there are only four);
        `Int.mul_emod : a * b % n = a % n * (b % n) % n`.
- 11.5: induction; the step adds `3 * ((k + 1) * (k + 2))`. You need `2 ∣ (k + 1) * (k + 2)`;
        `Nat.even_or_odd k` gives a case split.
-/

-- 11.1
example (x : ℝ) (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x - 1) * (x + 1) = 0 := by linarith
  have h2 : x - 1 = 0 ∨ x + 1 = 0 := by exact mul_eq_zero.mp h1
  rcases h2 with a | b
  · left
    linarith
  · right
    linarith

-- 11.2
example (a b : ℝ) (h : a + b = 1) : a * b ≤ 1 / 4 := by
  have h1 : b = 1 - a := by linarith
  rw [h1]
  nlinarith [sq_nonneg (a - 1/2)]

-- 11.3.a
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  have h1 : √x^2 = x := by
    refine Real.sq_sqrt ?_
    linarith
  have h2 : √x * √(1/x) = 1 := by
    rw [← Real.sqrt_mul hx.le]
    refine Real.sqrt_eq_one.mpr ?_
    refine mul_one_div_cancel ?_
    linarith
  have h3 : √(1/x)^2 = 1/x := by
    refine Real.sq_sqrt ?_
    refine one_div_nonneg.mpr ?_
    linarith
  nlinarith [sq_nonneg (√x - √(1/x))]

-- 11.3.b
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  have h1 : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have h2 : x + 1 / x = (x - 1) ^ 2 / x + 2 := by
    linarith
  rw [h2]
  simp only [ge_iff_le, le_add_iff_nonneg_left]
  have h3 : (x - 1) ^ 2 ≥ 0 := by
    nlinarith [sq_nonneg (x - 1)]
  field_simp
  linarith

-- 11.4
example (x y : ℤ) : x ^ 2 ≠ 4 * y + 3 := by
  intro h
  have hx : x%2 = 0 ∨ x%4 = 1 ∨ x%4 = 3 := by omega
  rcases hx with hx | hx | hx
  · have h1 : ∃ k, x = 2*k := by
      use x/2
      omega
    obtain ⟨a, rfl⟩ := h1
    ring_nf at h
    omega
  · have h2 : ∃ k, x = 4*k + 1 := by
      use (x - 1)/4
      omega
    obtain ⟨a, rfl⟩ := h2
    ring_nf at h
    omega
  · have h3 : ∃ k, x = 4*k + 3 := by
      use (x - 3)/4
      omega
    obtain ⟨a, rfl⟩ := h3
    ring_nf at h
    omega

-- 11.5
example (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    ring_nf
    ring_nf at ih
    have h1 : 6 ∣ 6 + 9*k + 3*k^2 := by
      have h12 : 2 ∣ 6 + 8*k + 2*k^2 + (k + k^2) := by
        refine (Nat.dvd_add_iff_right ?_).mp ?_
        · omega
        · have ha : k + k^2 = k * (k + 1) := by ring
          rw [ha]
          exact Nat.two_dvd_mul_add_one k
      have h13 : 3 ∣ 6 + 9*k + 3*k^2 := by omega
      have h2 : Nat.Coprime 2 3 := by norm_num
      have hsub : 6 + 8 * k + 2 * k ^ 2 + (k + k ^ 2) = 6 + 9 * k + 3 * k ^ 2 := by ring
      rw [hsub] at h12
      have h3 : 2*3 ∣  6 + 9 * k + 3 * k ^ 2 := by
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h2 h12 h13
      have : 2*3 = 6 := by rfl
      rw [this] at h3
      exact h3
    have h4 : 6 + k * 11 + k ^ 2 * 6 + k ^ 3
      = (k * 2 + k ^ 2 * 3 + k ^ 3) + (6 + 9 * k + 3 * k ^ 2) := by ring
    rw [h4]
    exact (Nat.dvd_add_iff_right ih).mp h1

end CoreTactics
