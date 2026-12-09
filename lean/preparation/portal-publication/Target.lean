import Mathlib.Data.Nat.Choose.Vandermonde

open Finset Finset.Nat

/-- The shifted binomial basis function, evaluated at a natural argument. -/
def ThanatipanondaShiftedBinomial.B (d j n : ℕ) : ℤ := (n + d * j).choose j

/-- Kronecker delta at power one, followed by the fixed integer recursion. -/
def ThanatipanondaShiftedBinomial.a (k : ℕ) (T : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | 1 => fun j => if j = k then 1 else 0
  | r + 2 => fun j =>
      ∑ i ∈ range ((r + 1) * k + 1), T j i * ThanatipanondaShiftedBinomial.a k T (r + 1) i

/-- Thanatipanonda's Conjecture 4.1, with finite-support bounds for both sums. -/
def wishpool_target_prop : Prop := ∀ d k : ℕ, ∃ T : ℕ → ℕ → ℤ,
  (∀ i j, i + k < j → T j i = 0) ∧
  let c : ℕ → ℕ → ℤ := ThanatipanondaShiftedBinomial.a k T
  ∀ r, 1 ≤ r → (∀ j, r * k < j → c r j = 0) ∧
    ∀ n, ThanatipanondaShiftedBinomial.B d k n ^ r =
      ∑ j ∈ range (r * k + 1), c r j * ThanatipanondaShiftedBinomial.B d j n
