-- trureturing-ref: 6d94a047e581fac2102281f0aa115e7f82abe055
import Target
import Erdos536.QuadraticPrimeBandRootComplete
import Erdos536.StatementEquivalence

/-
The accompanying Erdos536 modules adapt Shouqiao Wang's formalization at
https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/536/lean
to the Lean and Mathlib versions pinned for this topic.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Filter

private theorem wishpool_from_positive_density (density : Erdos536.PositiveDensityFormulation) :
    wishpool_target_prop := by
  intro ε positive
  obtain ⟨N₀, bound⟩ := eventually_atTop.mp (density ε positive)
  refine ⟨N₀, fun N hN A hA hs => ?_⟩
  obtain ⟨a, ha, b, hb, c, hc, distinct, eq₁, eq₂⟩ := bound N hN.le A hA hs
  have ab : a ≠ b := by
    intro eq
    subst b
    simp at distinct
    have card_bound : ({a, c} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have bc : b ≠ c := by
    intro eq
    subst c
    simp at distinct
    have card_bound : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have ac : a ≠ c := by
    intro eq
    subst c
    simp at distinct
    have card_bound : ({b, a} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  exact ⟨a, b, c, ha, hb, hc, ab, bc, ac, eq₁, eq₂⟩

theorem wishpool_solution : wishpool_target_prop :=
  wishpool_from_positive_density
    (Erdos536.mainTheorem_iff_positiveDensity.mp Erdos536.erdos536_complete)
