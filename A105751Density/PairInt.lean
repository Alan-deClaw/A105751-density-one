import Mathlib

/-! Generic integer lemmas for the pair lemma. -/

open Finset

namespace A105751Density

section
variable {p : ℕ} [hpf : Fact p.Prime]

/-- Square roots of -1 mod p^M are unique up to sign (p odd). -/
theorem sqrt_pm (hp2 : p ≠ 2) (M : ℕ) (r s : ℤ) (hr : (p : ℤ) ^ M ∣ r ^ 2 + 1)
    (hs : (p : ℤ) ^ M ∣ s ^ 2 + 1) : (p : ℤ) ^ M ∣ r - s ∨ (p : ℤ) ^ M ∣ r + s := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have hprod : (p : ℤ) ^ M ∣ (r - s) * (r + s) := by
    have e : (r - s) * (r + s) = (r ^ 2 + 1) - (s ^ 2 + 1) := by ring
    rw [e]; exact dvd_sub hr hs
  rcases M.eq_zero_or_pos with hM | hM
  · left; simp [hM]
  by_cases h1 : (p : ℤ) ∣ r + s
  · by_cases h2 : (p : ℤ) ∣ r - s
    · exfalso
      have h3 : (p : ℤ) ∣ 2 * r := by
        have := dvd_add h1 h2; rw [show r + s + (r - s) = 2 * r by ring] at this; exact this
      have hpr : (p : ℤ) ∣ r := by
        rcases hpZ.dvd_or_dvd h3 with h | h
        · have : p ∣ 2 := by exact_mod_cast h
          have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp this
          exact absurd this hp2
        · exact h
      have hp1 : (p : ℤ) ∣ r ^ 2 + 1 := (dvd_pow_self _ (by omega)).trans hr
      have : (p : ℤ) ∣ 1 := by
        have := dvd_sub hp1 (dvd_pow hpr (by norm_num : (2 : ℕ) ≠ 0)); simpa using this
      exact hpZ.not_unit (isUnit_of_dvd_one this)
    · right
      have hc : IsCoprime ((p : ℤ) ^ M) (r - s) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr h2)
      exact hc.dvd_of_dvd_mul_left hprod
  · left
    have hc : IsCoprime ((p : ℤ) ^ M) (r + s) :=
      IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr h1)
    exact hc.dvd_of_dvd_mul_right hprod

/-- Valuation is determined modulo `p^K` when it is `< K`. -/
theorem val_congr (K : ℕ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : (p : ℤ) ^ K ∣ x - y)
    (hv : padicValInt p x < K) : padicValInt p y = padicValInt p x := by
  have hdx : (p : ℤ) ^ padicValInt p x ∣ x := padicValInt_dvd x
  have h1 : (p : ℤ) ^ padicValInt p x ∣ y := by
    have : (p : ℤ) ^ padicValInt p x ∣ x - y := (pow_dvd_pow _ hv.le).trans hxy
    have := dvd_sub hdx this; simpa using this
  have hge : padicValInt p x ≤ padicValInt p y :=
    ((padicValInt_dvd_iff _ y).mp h1).resolve_left hy
  by_contra hne
  have hlt : padicValInt p x + 1 ≤ padicValInt p y := by omega
  have h2 : (p : ℤ) ^ (padicValInt p x + 1) ∣ y := (pow_dvd_pow _ hlt).trans (padicValInt_dvd y)
  have h3 : (p : ℤ) ^ (padicValInt p x + 1) ∣ x := by
    have : (p : ℤ) ^ (padicValInt p x + 1) ∣ x - y := (pow_dvd_pow _ (by omega)).trans hxy
    have := dvd_add this h2; simpa using this
  have := ((padicValInt_dvd_iff _ x).mp h3).resolve_left hx
  omega

/-- Products of linear factors are congruent when the roots are. -/
theorem prod_congr_root (M : ℕ) (r r' : ℤ) (h : (p : ℤ) ^ M ∣ r - r') (S : Finset ℕ)
    (c : ℕ → ℤ) :
    (p : ℤ) ^ M ∣ (∏ k ∈ S, (1 + c k * r)) - ∏ k ∈ S, (1 + c k * r') := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have e : (1 + c a * r) * (∏ k ∈ S, (1 + c k * r)) - (1 + c a * r') * ∏ k ∈ S, (1 + c k * r')
        = c a * (r - r') * (∏ k ∈ S, (1 + c k * r)) +
          (1 + c a * r') * ((∏ k ∈ S, (1 + c k * r)) - ∏ k ∈ S, (1 + c k * r')) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) (dvd_mul_of_dvd_right ih _)

/-- Integer pair lemma. -/
theorem pair_int (A s E : ℕ) (X Y U V : ℤ) (hX : X ≠ 0) (hA : padicValInt p X = A)
    (h1 : (p : ℤ) ^ (A + E) ∣ X - Y) (h2 : (p : ℤ) ^ (A + s + E) ∣ X * U - Y * V)
    (hV : (p : ℤ) ^ s ∣ V) : (p : ℤ) ^ (s + E) ∣ U - V := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  obtain ⟨u, hu⟩ : (p : ℤ) ^ A ∣ X := hA ▸ padicValInt_dvd X
  have hpu : ¬ (p : ℤ) ∣ u := by
    intro hd
    have : (p : ℤ) ^ (A + 1) ∣ X := by rw [hu, pow_succ]; exact mul_dvd_mul_left _ hd
    have := ((padicValInt_dvd_iff _ X).mp this).resolve_left hX
    omega
  have key : X * (U - V) = (X * U - Y * V) - (X - Y) * V := by ring
  have h3 : (p : ℤ) ^ (A + s + E) ∣ (X - Y) * V := by
    rw [show A + s + E = (A + E) + s by ring, pow_add]; exact mul_dvd_mul h1 hV
  have h4 : (p : ℤ) ^ A * (p : ℤ) ^ (s + E) ∣ (p : ℤ) ^ A * (u * (U - V)) := by
    rw [← pow_add, show A + (s + E) = A + s + E by ring, ← mul_assoc, ← hu, key]
    exact dvd_sub h2 h3
  have h5 : (p : ℤ) ^ (s + E) ∣ u * (U - V) :=
    (mul_dvd_mul_iff_left (pow_ne_zero A (by exact_mod_cast hpf.out.ne_zero))).mp h4
  have hc : IsCoprime ((p : ℤ) ^ (s + E)) u :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hpu)
  exact hc.dvd_of_dvd_mul_left h5

end
end A105751Density
