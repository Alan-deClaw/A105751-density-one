import Mathlib

/-!
# Root density of a fixed nonzero integer polynomial modulo p^E

For a fixed `f ≠ 0` in `ℤ[X]`, `#{x < p^E : p^E ∣ f x} / p^E → 0`.
The proof is by induction on the degree, using the derivative and a Taylor/Hensel step.
It is valid with repeated roots: roots where `p^t ∣ f'` are counted with the inductive hypothesis.
-/

open Finset Polynomial Filter

namespace A105751Density

/-- Number of roots of `f` modulo `p^E` among `0 ≤ x < p^E`. -/
noncomputable def rc (p : ℕ) (f : ℤ[X]) (E : ℕ) : ℕ :=
  ((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ E ∣ f.eval (x : ℤ))).card

theorem periodic_count' (f : ℕ → Prop) [DecidablePred f] (m : ℕ) (hm : 0 < m)
    (hf : ∀ n, f n → f (n % m)) (N : ℕ) :
    ((range N).filter f).card ≤ (N / m + 1) * ((range m).filter f).card := by
  classical
  have hinj : Set.InjOn (fun n => (n / m, n % m)) (((range N).filter f : Finset ℕ) : Set ℕ) := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    have e1 := Nat.div_add_mod x m
    have e2 := Nat.div_add_mod y m
    rw [hxy.1, hxy.2] at e1; omega
  calc ((range N).filter f).card
      = (((range N).filter f).image (fun n => (n / m, n % m))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (N / m + 1) ×ˢ (range m).filter f).card := by
        apply card_le_card
        intro z hz
        rw [mem_image] at hz
        obtain ⟨n, hn, rfl⟩ := hz
        simp only [mem_filter, mem_range] at hn
        simp only [mem_product, mem_range, mem_filter]
        refine ⟨?_, Nat.mod_lt _ hm, hf n hn.2⟩
        have : n / m ≤ N / m := Nat.div_le_div_right hn.1.le
        omega
    _ = (N / m + 1) * ((range m).filter f).card := by rw [card_product, card_range]

/-- Valuation step: `p^E ∣ u*w`, `¬ p^t ∣ w`, `t ≤ E` ⇒ `p^(E-t+1) ∣ u`. -/
theorem val_step {p : ℕ} (hp : p.Prime) {E t : ℕ} (htE : t ≤ E) (u w : ℤ)
    (h : (p : ℤ) ^ E ∣ u * w) (hw : ¬ (p : ℤ) ^ t ∣ w) : (p : ℤ) ^ (E - t + 1) ∣ u := by
  haveI := Fact.mk hp
  by_cases hu : u = 0
  · simp [hu]
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  rw [padicValInt_dvd_iff] at h ⊢
  rw [padicValInt_dvd_iff] at hw
  push_neg at hw
  rcases h with h | h
  · exact absurd h (mul_ne_zero hu hw0)
  rw [padicValInt.mul hu hw0] at h
  right; omega

/-- Roots of `f` mod `p^E` with `¬ p^t ∣ f'(x)` number at most `p^(2t)`. -/
theorem simple_count {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {E t : ℕ} (htE : t ≤ E) :
    ((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ E ∣ f.eval (x : ℤ) ∧
      ¬ (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ))).card ≤ p ^ t * p ^ t := by
  classical
  set m := p ^ (E - t + 1) with hm
  have hp0 : 0 < p := hp.pos
  have hm0 : 0 < m := pow_pos hp0 _
  have hinj : Set.InjOn (fun n => (n % p ^ t, n / m))
      (((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ E ∣ f.eval (x : ℤ) ∧
        ¬ (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ)) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    -- p^t ∣ y - x
    have hd : (p : ℤ) ^ t ∣ (y : ℤ) - x := by
      have h1 := Nat.div_add_mod x (p ^ t)
      have h2 := Nat.div_add_mod y (p ^ t)
      have : (y : ℤ) - x = (p : ℤ) ^ t * ((y / p ^ t : ℕ) - (x / p ^ t : ℕ)) := by
        have e1 : (x : ℤ) = ((p ^ t * (x / p ^ t) + x % p ^ t : ℕ) : ℤ) := by rw [h1]
        have e2 : (y : ℤ) = ((p ^ t * (y / p ^ t) + y % p ^ t : ℕ) : ℤ) := by rw [h2]
        rw [e1, e2, hxy.1]; push_cast; ring
      rw [this]; exact dvd_mul_right _ _
    obtain ⟨k, hk⟩ := binomExpansion f (x : ℤ) ((y : ℤ) - x)
    have hk' : f.eval (y : ℤ) - f.eval (x : ℤ) =
        ((y : ℤ) - x) * ((derivative f).eval (x : ℤ) + k * ((y : ℤ) - x)) := by
      have : (x : ℤ) + ((y : ℤ) - x) = y := by ring
      rw [this] at hk; rw [hk]; ring
    have hprod : (p : ℤ) ^ E ∣ ((y : ℤ) - x) * ((derivative f).eval (x : ℤ) + k * ((y : ℤ) - x)) := by
      rw [← hk']; exact dvd_sub hy.2.1 hx.2.1
    have hw : ¬ (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ) + k * ((y : ℤ) - x) := by
      intro hc
      apply hx.2.2
      have := dvd_sub hc (dvd_mul_of_dvd_right hd k)
      simpa using this
    have hu := val_step hp htE _ _ hprod hw
    -- now y ≡ x mod m and same quotient
    obtain ⟨c, hc⟩ := hu
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    have hmod : x % m = y % m := by
      have : ((x : ℤ) % (m : ℤ)) = ((y : ℤ) % (m : ℤ)) := by
        have hy' : (y : ℤ) = x + (m : ℤ) * c := by
          rw [hm]; push_cast; linarith
        rw [hy', Int.add_mul_emod_self_left]
      exact_mod_cast this
    rw [← h1, ← h2, hxy.2, hmod]
  calc _ = (((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ E ∣ f.eval (x : ℤ) ∧
        ¬ (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ))).image (fun n => (n % p ^ t, n / m))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (p ^ t) ×ˢ range (p ^ t)).card := by
        apply card_le_card
        intro z hz
        rw [mem_image] at hz
        obtain ⟨n, hn, rfl⟩ := hz
        simp only [mem_filter, mem_range] at hn
        simp only [mem_product, mem_range]
        refine ⟨Nat.mod_lt _ (pow_pos hp0 _), ?_⟩
        rw [Nat.div_lt_iff_lt_mul hm0]
        calc n < p ^ E := hn.1
          _ ≤ p ^ t * m := by
            rw [hm, ← pow_add]; exact Nat.pow_le_pow_right hp0 (by omega)
    _ = p ^ t * p ^ t := by rw [card_product, card_range]

/-- Constant case. -/
theorem const_case {p : ℕ} (hp : p.Prime) (c : ℤ) (hc : c ≠ 0) :
    ∀ E ≥ c.natAbs, rc p (C c) E = 0 := by
  intro E hE
  unfold rc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  rw [eval_C] at hx
  have h1 := Int.natAbs_dvd_natAbs.2 hx
  rw [Int.natAbs_pow] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hc) h1
  have h3 : E < p ^ E := Nat.lt_pow_self hp.one_lt
  simp at h2; omega

theorem poly_root_density {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ f : ℤ[X], f ≠ 0 → f.natDegree ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ E0 : ℕ, ∀ E ≥ E0, (rc p f E : ℝ) ≤ ε * (p ^ E : ℕ) := by
  have hp0 : 0 < p := hp.pos
  induction n with
  | zero =>
    intro f hf hd ε hε
    have hd0 : f.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hf ⊢
    have hc : f.coeff 0 ≠ 0 := fun h => hf (by rw [h, C_0])
    refine ⟨(f.coeff 0).natAbs, fun E hE => ?_⟩
    rw [const_case hp _ hc E hE]; simp; positivity
  | succ n ih =>
    intro f hf hd ε hε
    by_cases hd0 : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd0] at hf ⊢
      have hc : f.coeff 0 ≠ 0 := fun h => hf (by rw [h, C_0])
      refine ⟨(f.coeff 0).natAbs, fun E hE => ?_⟩
      rw [const_case hp _ hc E hE]; simp; positivity
    have hf' : derivative f ≠ 0 := derivative_ne_zero.2 hd0
    have hd' : (derivative f).natDegree ≤ n := by
      have := natDegree_derivative_lt hd0; omega
    obtain ⟨t0, ht0⟩ := ih (derivative f) hf' hd' (ε / 4) (by positivity)
    set t := t0 with htdef
    have hev : ∀ᶠ E in atTop, (2 / ε) * ((p ^ t * p ^ t : ℕ) : ℝ) ≤ ((p ^ E : ℕ) : ℝ) := by
      have : Tendsto (fun E : ℕ => ((p ^ E : ℕ) : ℝ)) atTop atTop := by
        have := tendsto_pow_atTop_atTop_of_one_lt (r := (p : ℝ)) (by exact_mod_cast hp.one_lt)
        simpa using this
      exact this.eventually_ge_atTop _
    obtain ⟨E1, hE1⟩ := eventually_atTop.1 hev
    refine ⟨max E1 t, fun E hE => ?_⟩
    have htE : t ≤ E := le_trans (le_max_right _ _) hE
    -- split
    have hsplit : rc p f E ≤
        ((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ))).card +
        ((range (p ^ E)).filter (fun x : ℕ => (p : ℤ) ^ E ∣ f.eval (x : ℤ) ∧
          ¬ (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ))).card := by
      unfold rc
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro x hx
      simp only [mem_filter, mem_union] at hx ⊢
      by_cases h : (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ)
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨hx.1, hx.2, h⟩
    have hA := periodic_count' (fun x : ℕ => (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ)) (p ^ t)
      (pow_pos hp0 t) (fun x hx => by
        have h1 := sub_dvd_eval_sub (x : ℤ) ((x % p ^ t : ℕ) : ℤ) (derivative f)
        have h2 : (p : ℤ) ^ t ∣ (x : ℤ) - ((x % p ^ t : ℕ) : ℤ) := by
          have := Nat.div_add_mod x (p ^ t)
          have e : (x : ℤ) - ((x % p ^ t : ℕ) : ℤ) = (p : ℤ) ^ t * ((x / p ^ t : ℕ) : ℤ) := by
            have e1 : (x : ℤ) = ((p ^ t * (x / p ^ t) + x % p ^ t : ℕ) : ℤ) := by rw [this]
            rw [e1]; push_cast; ring
          rw [e]; exact dvd_mul_right _ _
        have h3 := dvd_sub hx (h2.trans h1)
        simpa using h3) (p ^ E)
    have hB := simple_count hp f htE
    have hrc := ht0 t le_rfl
    unfold rc at hrc
    have hE1' := hE1 E (le_trans (le_max_left _ _) hE)
    have hq : ((p ^ E / p ^ t : ℕ) : ℝ) * ((p ^ t : ℕ) : ℝ) ≤ ((p ^ E : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    have hpt : ((p ^ t : ℕ) : ℝ) ≤ ((p ^ E : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hp0 htE
    have hsplit' : (rc p f E : ℝ) ≤ ((p ^ E / p ^ t + 1 : ℕ) : ℝ) *
        (((range (p ^ t)).filter (fun x : ℕ => (p : ℤ) ^ t ∣ (derivative f).eval (x : ℤ))).card : ℝ)
        + ((p ^ t * p ^ t : ℕ) : ℝ) := by
      have := le_trans hsplit (Nat.add_le_add hA hB)
      exact_mod_cast this
    have hBB : ((p ^ t * p ^ t : ℕ) : ℝ) ≤ ε / 2 * ((p ^ E : ℕ) : ℝ) := by
      have := hE1'
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
      nlinarith
    calc (rc p f E : ℝ) ≤ _ := hsplit'
      _ ≤ ((p ^ E / p ^ t + 1 : ℕ) : ℝ) * (ε / 4 * ((p ^ t : ℕ) : ℝ)) + ε / 2 * ((p ^ E : ℕ) : ℝ) := by
          gcongr
      _ = ε / 4 * (((p ^ E / p ^ t : ℕ) : ℝ) * ((p ^ t : ℕ) : ℝ)) + ε / 4 * ((p ^ t : ℕ) : ℝ)
            + ε / 2 * ((p ^ E : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ε / 4 * ((p ^ E : ℕ) : ℝ) + ε / 4 * ((p ^ E : ℕ) : ℝ) + ε / 2 * ((p ^ E : ℕ) : ℝ) := by
          gcongr
      _ = ε * ((p ^ E : ℕ) : ℝ) := by ring

/-- `(A_h, B_h)` with `A_h + i B_h = ∏_{k<h} (1 + (X+k+1) i)` (real and imaginary parts). -/
noncomputable def AB : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | h + 1 => ((AB h).1 - (X + C ((h + 1 : ℕ) : ℤ)) * (AB h).2,
      (AB h).2 + (X + C ((h + 1 : ℕ) : ℤ)) * (AB h).1)

theorem ab_congr {R : Type*} [CommRing R] (q r z : R) (hr : q ∣ r ^ 2 + 1) (h : ℕ) :
    q ∣ ((AB h).1.eval₂ (Int.castRingHom R) z + r * (AB h).2.eval₂ (Int.castRingHom R) z) -
      ∏ k ∈ range h, (1 + (z + ((k + 1 : ℕ) : R)) * r) := by
  induction h with
  | zero => simp [AB]
  | succ h ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := hr
    simp only [AB, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_natCast, prod_range_succ,
      eq_intCast, Int.cast_natCast] at hm ⊢
    set A := (AB h).1.eval₂ (Int.castRingHom R) z
    set B := (AB h).2.eval₂ (Int.castRingHom R) z
    set P := ∏ k ∈ range h, (1 + (z + ((k + 1 : ℕ) : R)) * r)
    refine ⟨m * (1 + (z + ((h + 1 : ℕ) : R)) * r) - (z + ((h + 1 : ℕ) : R)) * B * n, ?_⟩
    linear_combination (1 + (z + ((h + 1 : ℕ) : R)) * r) * hm - (z + ((h + 1 : ℕ) : R)) * B * hn

theorem B_ne_zero (h : ℕ) (hh : 1 ≤ h) : (AB h).2 ≠ 0 := by
  intro hB
  have h1 := ab_congr (0 : ℂ) Complex.I (Complex.I - 1) (by simp) h
  have h2 := ab_congr (0 : ℂ) (-Complex.I) (Complex.I - 1) (by simp) h
  rw [zero_dvd_iff, hB, eval₂_zero, mul_zero, add_zero] at h1 h2
  have hU : ∏ k ∈ range h, (1 + (Complex.I - 1 + ((k + 1 : ℕ) : ℂ)) * Complex.I) = 0 :=
    prod_eq_zero (mem_range.2 (by omega : 0 < h)) (by simp)
  have hV : ∏ k ∈ range h, (1 + (Complex.I - 1 + ((k + 1 : ℕ) : ℂ)) * -Complex.I) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k _ hk
    have := congrArg Complex.re hk
    simp at this
  rw [hU, sub_zero] at h1
  rw [h1, zero_sub, neg_eq_zero] at h2
  exact hV h2

end A105751Density
