import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Finite

def mkSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

def mkRun (r : ℕ) : Prop :=
  mkSemiprime (r ^ 2) ∧ mkSemiprime (r ^ 2 + 1) ∧ mkSemiprime (r ^ 2 + 2)

def wishpool_target_prop : Prop :=
  ∀ r : ℕ, mkRun r → ∃ p : ℕ, 2 * p = r ^ 2 + 1 ∧ ¬ mkRun p
