/-
  Main Theorem Assembly for the Complete Resolution of Conjecture 10.3(a),
  Remark 10.4, and Remark 10.6 of Alanazi, Kalita, Mahanta, and Saikia
  (arXiv:2611.38934v1) under Convention (A).

  Pure Lean 4.14.0 (no Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`).
-/

import PartitionParity.Defs
import PartitionParity.Transfer
import PartitionParity.Prop1
import PartitionParity.TailTheorems
import PartitionParity.FiniteCheck

namespace PartitionParity

/-- **Theorem 1.1(a) (Resolution of Remark 10.4):**
    For every integer `m ≥ 1`, `4 * q_od^eu,(A)(2m) < p(m)`. -/
theorem remark_10_4 (m : Nat) (hm : 1 ≤ m) :
    4 * q_od_eu_A (2 * m) < p m := by
  by_cases h : m < 2000
  · exact even_finite m hm h
  · exact even_tail m (by omega)

/-- **Theorem 1.1(b) (Resolution of Conjecture 10.3(a) for all even `n ≥ 2`):**
    For every even integer `n ≥ 2`, `5 * q_od^eu,(A)(n) < q_eu^od,(A)(n)`. -/
theorem conjecture_10_3_a (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    5 * q_od_eu_A n < q_eu_od_A n := by
  have hm : 1 ≤ n / 2 := by omega
  have heq : n = 2 * (n / 2) := by omega
  rw [heq]
  have h1 := remark_10_4 (n / 2) hm
  have h2 := q_eu_od_ge_add_p (n / 2) hm
  omega

/-- **Theorem 1.2 (Complete Resolution of Remark 10.6 for all odd `n`):**
    For every odd integer `n`, `5 * q_od^eu,(A)(n) < q_eu^od,(A)(n)` if and only if `n ≥ 61`. -/
theorem remark_10_6_odd (n : Nat) (hodd : n % 2 = 1) :
    5 * q_od_eu_A n < q_eu_od_A n ↔ 61 ≤ n := by
  have heq : n = 2 * (n / 2) + 1 := by omega
  rw [heq]
  constructor
  · intro hlt
    by_cases h30 : n / 2 < 30
    · have hfail := odd_small_fail (n / 2) h30
      omega
    · omega
  · intro h61
    have h30 : 30 ≤ n / 2 := by omega
    by_cases h2400 : n / 2 < 2400
    · exact odd_finite (n / 2) h30 h2400
    · exact odd_tail (n / 2) (by omega)

/-- **Corollary 1.3 (Complete Classification for all `n ≥ 1`):**
    For every integer `n ≥ 1`, `q_eu^od,(A)(n) > 5 * q_od^eu,(A)(n)` if and only if
    either `n ≥ 2` is even or `n ≥ 61` is odd. -/
theorem complete_classification (n : Nat) (hn : 1 ≤ n) :
    5 * q_od_eu_A n < q_eu_od_A n ↔ (2 ≤ n ∧ n % 2 = 0) ∨ (61 ≤ n ∧ n % 2 = 1) := by
  by_cases hev : n % 2 = 0
  · have hn2 : 2 ≤ n := by omega
    constructor
    · intro _; exact Or.inl ⟨hn2, hev⟩
    · intro _; exact conjecture_10_3_a n hn2 hev
  · have hod : n % 2 = 1 := by omega
    rw [remark_10_6_odd n hod]
    constructor
    · intro h61; exact Or.inr ⟨h61, hod⟩
    · rintro (⟨_, h0⟩ | ⟨h61, _⟩)
      · omega
      · exact h61

end PartitionParity
