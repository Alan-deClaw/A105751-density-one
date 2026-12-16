import Mathlib
open Complex
namespace A105751Density
/-- Copied verbatim from formal-conjectures `FormalConjectures/OEIS/105751.lean`. -/
noncomputable def a (n : ℕ) : ℤ :=
  let productTerm (k : ℕ) : ℂ := 1 + (k : ℂ) * I
  Int.floor (((Finset.range (n + 1)).prod productTerm).im)
end A105751Density
