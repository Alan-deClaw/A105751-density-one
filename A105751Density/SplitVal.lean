import Mathlib
import A105751Density.Defs

/-!
# Upper bound for a split valuation:  (p-1) v_p(∏_{k≤n} (1+k r)) ≤ n + (p-1)(2 log_p n + 2)
when `p^K ∣ r^2 + 1` with `K ≥ 3n+3`.
-/

open Finset

namespace A105751Density

section
variable {p : ℕ} [hpf : Fact p.Prime]

theorem pow_gt_sq_succ (hp : 1 < p) (n : ℕ) : n ^ 2 + 1 ≤ p ^ (2 * Nat.log p n + 2) := by
  have h1 : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp n
  have h2 : (n + 1) ^ 2 ≤ (p ^ (Nat.log p n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  rw [← pow_mul] at h2
  have : 2 * Nat.log p n + 2 = (Nat.log p n + 1) * 2 := by ring
  rw [this]; nlinarith

theorem factor_val_le (n K k : ℕ) (hK : 3 * n + 3 ≤ K) (hk : k ≤ n) (r : ℤ)
    (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) (hx : (1 : ℤ) + k * r ≠ 0) :
    padicValInt p (1 + (k : ℤ) * r) ≤ 2 * Nat.log p n + 2 := by
  have hp := hpf.out.one_lt
  by_contra hlt
  push_neg at hlt
  set L := 2 * Nat.log p n + 2
  have hd1 : (p : ℤ) ^ (L + 1) ∣ 1 + (k : ℤ) * r :=
    (pow_dvd_pow _ hlt).trans (padicValInt_dvd _)
  have hLK : L + 1 ≤ K := by
    have := Nat.log_le_self p n; omega
  have hd2 : (p : ℤ) ^ (L + 1) ∣ r ^ 2 + 1 := by
    refine (pow_dvd_pow (p : ℤ) hLK).trans ?_; exact_mod_cast hr
  have hd3 : (p : ℤ) ^ (L + 1) ∣ 1 + (k : ℤ) ^ 2 := by
    have e : (1 : ℤ) + (k : ℤ) ^ 2 =
        (1 + (k : ℤ) * r) * (1 - (k : ℤ) * r) + (k : ℤ) ^ 2 * (r ^ 2 + 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hd4 : p ^ (L + 1) ∣ 1 + k ^ 2 := by exact_mod_cast hd3
  have hle := Nat.le_of_dvd (by positivity) hd4
  have hk2 : 1 + k ^ 2 ≤ n ^ 2 + 1 := by nlinarith
  have hpow : n ^ 2 + 1 ≤ p ^ L := pow_gt_sq_succ hp n
  have : p ^ L < p ^ (L + 1) := Nat.pow_lt_pow_right hp (by omega)
  omega

theorem count_le (n j : ℕ) (r : ℤ) (hpr : ¬ (p : ℤ) ∣ r) :
    ((range (n + 1)).filter (fun k : ℕ => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)).card
      ≤ n / p ^ j + 1 := by
  classical
  set S := (range (n + 1)).filter (fun k : ℕ => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have hcop : IsCoprime ((p : ℤ) ^ j) r :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hpr)
  have hmod : ∀ x ∈ S, ∀ y ∈ S, y % p ^ j = x % p ^ j := by
    intro x hx y hy
    simp only [S, mem_filter] at hx hy
    have h := dvd_sub hx.2 hy.2
    have e : (1 + (x : ℤ) * r) - (1 + (y : ℤ) * r) = ((x : ℤ) - y) * r := by ring
    rw [e] at h
    have h' : (p : ℤ) ^ j ∣ (x : ℤ) - y := hcop.dvd_of_dvd_mul_right h
    have h'' : ((p ^ j : ℕ) : ℤ) ∣ (x : ℤ) - y := by exact_mod_cast h'
    exact (Nat.modEq_iff_dvd.mpr h'')
  have hpos : 0 < p ^ j := pow_pos hpf.out.pos j
  have hinj : Set.InjOn (fun k => k / p ^ j) (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only at hxy
    have hm := hmod x hx y hy
    have e1 := Nat.div_add_mod x (p ^ j)
    have e2 := Nat.div_add_mod y (p ^ j)
    rw [hxy] at e1
    omega
  calc S.card = (S.image (fun k => k / p ^ j)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (n / p ^ j + 1)).card := by
        apply card_le_card
        intro z hz
        rw [mem_image] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        simp only [S, mem_filter, mem_range] at hk
        rw [mem_range]
        have : k / p ^ j ≤ n / p ^ j := Nat.div_le_div_right (by omega)
        omega
    _ = n / p ^ j + 1 := card_range _

theorem val_eq_card (x : ℤ) (hx : x ≠ 0) (L : ℕ) (hL : padicValInt p x ≤ L) :
    padicValInt p x = ((Icc 1 L).filter (fun j => (p : ℤ) ^ j ∣ x)).card := by
  have : (Icc 1 L).filter (fun j => (p : ℤ) ^ j ∣ x) = Icc 1 (padicValInt p x) := by
    ext j
    simp only [mem_filter, mem_Icc, padicValInt_dvd_iff j x, hx, false_or]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, le_trans h3 hL⟩, h3⟩
  rw [this, Nat.card_Icc]; omega

theorem val_prod (r : ℤ) (hnz : ∀ k : ℕ, (1 : ℤ) + k * r ≠ 0) (m : ℕ) :
    padicValInt p (∏ k ∈ range m, (1 + (k : ℤ) * r)) =
      ∑ k ∈ range m, padicValInt p (1 + (k : ℤ) * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ, padicValInt.mul, ih]
    · rw [prod_ne_zero_iff]; intro k _; exact hnz k
    · exact hnz m

theorem split_val_bound (n K : ℕ) (hK : 3 * n + 3 ≤ K) (r : ℤ)
    (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) (hnz : ∀ k : ℕ, (1 : ℤ) + k * r ≠ 0) :
    (p - 1) * padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
      ≤ n + (p - 1) * (2 * Nat.log p n + 2) := by
  classical
  set L := 2 * Nat.log p n + 2 with hLdef
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have hpr : ¬ (p : ℤ) ∣ r := by
    intro h
    have h1 : (p : ℤ) ∣ r ^ 2 + 1 := by
      have : (p : ℤ) ∣ ((p ^ K : ℕ) : ℤ) := by
        push_cast; exact dvd_pow_self _ (by omega)
      exact this.trans hr
    have h2 : (p : ℤ) ∣ r ^ 2 := dvd_pow h (by norm_num)
    have h3 : (p : ℤ) ∣ 1 := by have := dvd_sub h1 h2; simpa using this
    exact hpZ.not_unit (isUnit_of_dvd_one h3)
  have hv : padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r)) =
      ∑ k ∈ range (n + 1), ((Icc 1 L).filter (fun j => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)).card := by
    rw [val_prod r hnz]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    exact val_eq_card _ (hnz k) L (factor_val_le n K k hK (by omega) r hr (hnz k))
  have hswap : ∑ k ∈ range (n + 1), ((Icc 1 L).filter (fun j => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)).card
      = ∑ j ∈ Icc 1 L, ((range (n + 1)).filter (fun k : ℕ => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hcount : ∑ j ∈ Icc 1 L, ((range (n + 1)).filter (fun k : ℕ => (p : ℤ) ^ j ∣ 1 + (k : ℤ) * r)).card
      ≤ ∑ j ∈ Icc 1 L, (n / p ^ j + 1) := sum_le_sum (fun j _ => count_le n j r hpr)
  have hgeom : ∑ j ∈ Icc 1 L, (n / p ^ j + 1) ≤ n / (p - 1) + L := by
    rw [sum_add_distrib]
    have e : Icc 1 L = Ico 1 (L + 1) := rfl
    have h1 : ∑ j ∈ Ico 1 (L + 1), n / p ^ j ≤ n / (p - 1) := Nat.geom_sum_Ico_le hpf.out.two_le n _
    rw [e]
    simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega
  have htot : padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r)) ≤ n / (p - 1) + L := by
    rw [hv, hswap]; exact le_trans hcount hgeom
  have hmd : (p - 1) * (n / (p - 1)) ≤ n := Nat.mul_div_le n (p - 1)
  calc (p - 1) * padicValInt p (∏ k ∈ range (n + 1), (1 + (k : ℤ) * r))
      ≤ (p - 1) * (n / (p - 1) + L) := Nat.mul_le_mul_left _ htot
    _ = (p - 1) * (n / (p - 1)) + (p - 1) * L := by ring
    _ ≤ n + (p - 1) * L := by omega

end
end A105751Density
