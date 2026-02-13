import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Mathlib Example Code

This file demonstrates various Mathlib capabilities including:
- Basic theorem proving with tactics
- Number theory (primes)
- Real analysis
- Algebra (groups)
-/

-- ============================================
-- 1. Basic Logic and Tactics
-- ============================================

/-- A simple proof that P → P (identity). -/
theorem identity_implication (P : Prop) : P → P := by
  intro h
  exact h

/-- Modus ponens: if P → Q and P, then Q. -/
theorem modus_ponens (P Q : Prop) (hpq : P → Q) (hp : P) : Q := by
  exact hpq hp

/-- De Morgan's law: ¬(P ∨ Q) ↔ ¬P ∧ ¬Q. -/
theorem de_morgan_or (P Q : Prop) : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := by
  constructor
  · intro h
    constructor
    · intro hp; exact h (Or.inl hp)
    · intro hq; exact h (Or.inr hq)
  · intro ⟨hnp, hnq⟩ h
    cases h with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

-- ============================================
-- 2. Natural Number Arithmetic
-- ============================================

/-- A concrete example: the sum 0 + 1 + 2 + 3 + 4 = 10. -/
example : (∑ i ∈ Finset.range 5, i) = 10 := by decide

/-- 2 is a prime number. -/
example : Nat.Prime 2 := by decide

/-- 7 is a prime number. -/
example : Nat.Prime 7 := by decide

/-- Every natural number is either even or odd. -/
theorem even_or_odd (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  use n / 2
  omega

-- ============================================
-- 3. Algebraic Structures
-- ============================================

/-- In any group, (a * b)⁻¹ = b⁻¹ * a⁻¹. -/
theorem inv_mul_rev_example {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  exact mul_inv_rev a b

/-- Left cancellation in a group. -/
theorem left_cancel {G : Type*} [Group G] (a b c : G) (h : a * b = a * c) :
    b = c := by
  exact mul_left_cancel h

-- ============================================
-- 4. Real Analysis
-- ============================================

/-- The absolute value of a real number is non-negative. -/
theorem abs_nonneg_example (x : ℝ) : |x| ≥ 0 := by
  exact abs_nonneg x

/-- Triangle inequality for absolute values. -/
theorem triangle_ineq (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  exact abs_add_le x y

-- ============================================
-- 5. Modular Arithmetic
-- ============================================

/-- In ℤ/5ℤ, 3 + 4 = 2. -/
example : (3 : ZMod 5) + 4 = 2 := by decide

/-- In ℤ/7ℤ, 3 * 5 = 1 (i.e., 5 is the inverse of 3). -/
example : (3 : ZMod 7) * 5 = 1 := by decide

-- ============================================
-- 6. A more involved proof: √2 is irrational
-- (We use Mathlib's existing result)
-- ============================================

/-- √2 is irrational. -/
theorem sqrt2_irrational : Irrational (Real.sqrt 2) := by
  exact irrational_sqrt_two

#check irrational_sqrt_two
#check Nat.Prime
#check abs_add_le
