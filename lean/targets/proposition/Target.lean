import Mathlib

def wishpool_target_prop : Prop := (
∀ (ε : ℝ), 0 < ε →
  ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ < N →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
      ε * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a b c : ℕ,
        a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        Nat.lcm a b = Nat.lcm b c ∧ Nat.lcm b c = Nat.lcm a c
)
