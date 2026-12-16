import Mathlib

/-!
# Pair lemma, algebraic core (step 1 of the density-one argument)

In an integral domain, write `X = ϖ^A * u` with `u` a unit. If
`ϖ^(A+E) ∣ X - Y` and `ϖ^(A+s+E) ∣ X*U - Y*V` and `ϖ^s ∣ V`, then `ϖ^(s+E) ∣ U - V`.
(Applied in `ℤ_[p]` with `ϖ = p`, `X = X_n`, `U, V` the block products.)
-/

namespace A105751Density

theorem pair_core {R : Type*} [CommRing R] [IsDomain R] {ϖ X Y U V u : R} {A s E : ℕ}
    (hϖ : ϖ ≠ 0) (hX : X = ϖ ^ A * u) (hu : IsUnit u)
    (h1 : ϖ ^ (A + E) ∣ X - Y) (h2 : ϖ ^ (A + s + E) ∣ X * U - Y * V) (hV : ϖ ^ s ∣ V) :
    ϖ ^ (s + E) ∣ U - V := by
  -- X*(U - V) = (X*U - Y*V) - (X - Y)*V
  have key : X * (U - V) = (X * U - Y * V) - (X - Y) * V := by ring
  have h3 : ϖ ^ (A + s + E) ∣ (X - Y) * V := by
    have : ϖ ^ (A + s + E) = ϖ ^ (A + E) * ϖ ^ s := by rw [← pow_add]; ring_nf
    rw [this]; exact mul_dvd_mul h1 hV
  have h4 : ϖ ^ A * ϖ ^ (s + E) ∣ ϖ ^ A * ((U - V) * u) := by
    have : ϖ ^ A * ((U - V) * u) = X * (U - V) := by rw [hX]; ring
    rw [this, key, ← pow_add, show A + (s + E) = A + s + E by ring]
    exact dvd_sub h2 h3
  have h5 : ϖ ^ (s + E) ∣ (U - V) * u := (mul_dvd_mul_iff_left (pow_ne_zero A hϖ)).mp h4
  exact (IsUnit.dvd_mul_right hu).mp h5

end A105751Density
