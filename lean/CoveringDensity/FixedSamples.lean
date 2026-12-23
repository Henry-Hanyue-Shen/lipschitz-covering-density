import CoveringDensity.Base

/-! # The fixed-sample bound

A finite set S ⊂ D = Icc a b that is valid (property (G)) for the constant function 0 has
|S| + 1 ≥ ν |D| (M/ε)^d. Main result: `fixed_sample_bound`. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

/-- cone argument for the constant function: the balls of radius ε/M around S ∪ {x̂} cover D -/
theorem const_cover {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {S : Finset (Fin d → ℝ)} {xh : Fin d → ℝ}
    (hG : ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
      (∀ s ∈ S, u s = 0) → ∀ y ∈ Icc a b, u xh - u y ≤ ε) :
    ∀ y ∈ Icc a b, ∃ s ∈ insert xh S, M * ndist nm y s ≤ ε := by
  classical
  intro y hy
  by_contra hne
  push Not at hne
  obtain ⟨γ, hγ, hγS⟩ := exists_pos_le_finset (insert xh S) (fun s => M * ndist nm y s - ε)
    (fun s hs => by have := hne s hs; linarith)
  obtain ⟨u, hu⟩ : ∃ u : (Fin d → ℝ) → ℝ, ∀ z, u z = min 0 (M * ndist nm z y - (ε + γ)) :=
    ⟨_, fun _ => rfl⟩
  have hlip : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, |u x - u z| ≤ M * ndist nm x z := by
    intro x _ z _
    have h1 := abs_min_sub_min_le_max 0 (M * ndist nm x y - (ε + γ)) 0 (M * ndist nm z y - (ε + γ))
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1
    rw [hu x, hu z]
    refine h1.trans ?_
    have t1 := mul_le_mul_of_nonneg_left (ndist_triangle nm x z y) hM.le
    have t2 := mul_le_mul_of_nonneg_left (ndist_triangle nm z x y) hM.le
    rw [ndist_comm nm z x] at t2
    rw [abs_le]; constructor <;> linarith
  have hzero : ∀ s ∈ insert xh S, u s = 0 := by
    intro s hs
    have := hγS s hs
    rw [hu s, ndist_comm nm s y]
    exact min_eq_left (by linarith)
  have hy0 : u y = -(ε + γ) := by
    rw [hu y, ndist_self nm]
    exact (min_eq_right (by linarith)).trans (by ring)
  have := hG u hlip (fun s hs => hzero s (Finset.mem_insert_of_mem hs)) y hy
  rw [hzero xh (Finset.mem_insert_self _ _), hy0] at this
  linarith

/-- translates of the box cover the cube [0,L]^d: a cover of the box by balls of radius r gives a
cover of [0,L/r]^d by unit balls -/
theorem box_cover_ncov {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) {r : ℝ} (hr : 0 < r)
    {C0 : Finset (Fin d → ℝ)} (hC : ∀ y ∈ Icc a b, ∃ c ∈ C0, ndist nm y c ≤ r) {L : ℝ} (hL : 0 < L) :
    ncov nm (L / r) ≤ (∏ k, ⌈L / (b k - a k)⌉₊) * C0.card := by
  classical
  have hw : ∀ k, 0 < b k - a k := fun k => sub_pos.2 (hab k)
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℕ, ∀ k, m k = ⌈L / (b k - a k)⌉₊ := ⟨_, fun _ => rfl⟩
  have hm1 : ∀ k, 1 ≤ m k := fun k => by
    rw [hm k]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hL (hw k))).ne'
  let F : (Fin d → ℕ) × (Fin d → ℝ) → (Fin d → ℝ) :=
    fun p k => (p.2 k - a k + (p.1 k : ℝ) * (b k - a k)) / r
  have hcov : IsCover nm (L / r)
      (((Fintype.piFinset fun k => Finset.range (m k)) ×ˢ C0).image F) := by
    intro x hx
    let j : Fin d → ℕ := fun k => min ⌊r * x k / (b k - a k)⌋₊ (m k - 1)
    let y : Fin d → ℝ := fun k => a k + r * x k - (j k : ℝ) * (b k - a k)
    have hyk : ∀ k, a k ≤ y k ∧ y k ≤ b k := by
      intro k
      have hxk := hx k
      have ht0 : 0 ≤ r * x k := mul_nonneg hr.le hxk.1
      have htL : r * x k ≤ L := by
        have := (le_div_iff₀ hr).1 hxk.2
        linarith
      have hq0 : 0 ≤ r * x k / (b k - a k) := div_nonneg ht0 (hw k).le
      have h1 : (⌊r * x k / (b k - a k)⌋₊ : ℝ) ≤ r * x k / (b k - a k) := Nat.floor_le hq0
      have h2 : r * x k / (b k - a k) < ⌊r * x k / (b k - a k)⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ (hw k)] at h1
      rw [div_lt_iff₀ (hw k)] at h2
      by_cases hc : ⌊r * x k / (b k - a k)⌋₊ ≤ m k - 1
      · simp only [y, j]
        rw [min_eq_left hc]
        constructor <;> linarith
      · push Not at hc
        have h3 : ((m k - 1 : ℕ) : ℝ) + 1 ≤ ⌊r * x k / (b k - a k)⌋₊ := by exact_mod_cast hc
        have h5 : ((m k - 1 : ℕ) : ℝ) = m k - 1 := by rw [Nat.cast_sub (hm1 k)]; simp
        have h4 : L / (b k - a k) ≤ m k := by rw [hm k]; exact Nat.le_ceil _
        rw [div_le_iff₀ (hw k)] at h4
        have h6 : (m k : ℝ) * (b k - a k) ≤ ⌊r * x k / (b k - a k)⌋₊ * (b k - a k) :=
          mul_le_mul_of_nonneg_right (by linarith) (hw k).le
        simp only [y, j]
        rw [min_eq_right hc.le, h5]
        constructor <;> linarith
    have hy : y ∈ Icc a b := ⟨fun k => (hyk k).1, fun k => (hyk k).2⟩
    obtain ⟨c, hc, hdc⟩ := hC y hy
    refine ⟨F (j, c), Finset.mem_image.2 ⟨(j, c), Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun k => Finset.mem_range.2
        (lt_of_le_of_lt (min_le_right _ _) (by have := hm1 k; omega)), hc⟩, rfl⟩, ?_⟩
    have e : ndist nm x (F (j, c)) = ndist nm y c / r := by
      unfold ndist
      rw [show nm.N (y - c) / r = nm.N (r⁻¹ • (y - c)) by
        rw [nm.smul', abs_of_pos (inv_pos.2 hr)]; ring]
      congr 1; ext k
      simp only [F, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, div_le_one hr]
    exact hdc
  calc ncov nm (L / r) ≤ _ := ncov_le hcov
    _ ≤ ((Fintype.piFinset fun k => Finset.range (m k)) ×ˢ C0).card := Finset.card_image_le
    _ = (∏ k, ⌈L / (b k - a k)⌉₊) * C0.card := by
      simp [Finset.card_product, Fintype.card_piFinset, hm]

set_option linter.unusedVariables false in
/-- **Fixed-sample bound.** If a finite S ⊂ D admits a point x̂ ∈ D with property (G) for the
constant function 0, then |S| + 1 ≥ ν |D| (M/ε)^d. -/
theorem fixed_sample_bound {d : ℕ} (nm : BoxNorm d) (hd : 1 ≤ d) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) (S : Finset (Fin d → ℝ))
    (hS : (S : Set (Fin d → ℝ)) ⊆ Icc a b) (xh : Fin d → ℝ) (hxh : xh ∈ Icc a b)
    (hG : ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
      (∀ s ∈ S, u s = 0) → ∀ y ∈ Icc a b, u xh - u y ≤ ε) :
    nu nm * (∏ k, (b k - a k)) * (M / ε) ^ d ≤ S.card + 1 := by
  classical
  have hw : ∀ k, 0 < b k - a k := fun k => sub_pos.2 (hab k)
  have hr : 0 < ε / M := div_pos hε hM
  have hC : ∀ y ∈ Icc a b, ∃ c ∈ insert xh S, ndist nm y c ≤ ε / M := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := const_cover hM hε hG y hy
    exact ⟨s, hs, by rw [le_div_iff₀ hM]; linarith⟩
  have hcard : ((insert xh S).card : ℝ) ≤ S.card + 1 := by
    exact_mod_cast Finset.card_insert_le xh S
  have hN : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  -- for every L > 0
  have hL : ∀ L : ℝ, 0 < L →
      nu nm / (ε / M) ^ d ≤ (∏ k, (1 / (b k - a k) + 1 / L)) * ((S.card : ℝ) + 1) := by
    intro L hL
    have h1 : nu nm ≤ (ncov nm (L / (ε / M)) : ℝ) / (L / (ε / M)) ^ d := nu_le (div_pos hL hr)
    rw [le_div_iff₀ (pow_pos (div_pos hL hr) d)] at h1
    have h2 : (ncov nm (L / (ε / M)) : ℝ) ≤
        ((∏ k, ⌈L / (b k - a k)⌉₊ : ℕ) : ℝ) * ((insert xh S).card : ℝ) := by
      exact_mod_cast box_cover_ncov hab hr hC hL
    have h3 : ((∏ k, ⌈L / (b k - a k)⌉₊ : ℕ) : ℝ) ≤ ∏ k, (L / (b k - a k) + 1) := by
      rw [Nat.cast_prod]
      refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => ?_
      exact (Nat.ceil_lt_add_one (div_pos hL (hw k)).le).le
    have h4 : ∏ k, (L / (b k - a k) + 1) = L ^ d * ∏ k, (1 / (b k - a k) + 1 / L) := by
      have : ∀ k, L / (b k - a k) + 1 = L * (1 / (b k - a k) + 1 / L) := by
        intro k
        have := (hw k).ne'
        field_simp
      simp only [this]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP0 : (0 : ℝ) ≤ ∏ k, (L / (b k - a k) + 1) :=
      Finset.prod_nonneg fun k _ => by have := hw k; positivity
    have h5 : nu nm * (L / (ε / M)) ^ d ≤
        L ^ d * ((∏ k, (1 / (b k - a k) + 1 / L)) * ((S.card : ℝ) + 1)) := by
      calc nu nm * (L / (ε / M)) ^ d ≤ (ncov nm (L / (ε / M)) : ℝ) := h1
        _ ≤ ((∏ k, ⌈L / (b k - a k)⌉₊ : ℕ) : ℝ) * ((insert xh S).card : ℝ) := h2
        _ ≤ (∏ k, (L / (b k - a k) + 1)) * ((S.card : ℝ) + 1) :=
          mul_le_mul h3 hcard (by positivity) hP0
        _ = _ := by rw [h4]; ring
    rw [div_pow, show nu nm * (L ^ d / (ε / M) ^ d) = L ^ d * (nu nm / (ε / M) ^ d) by ring] at h5
    exact le_of_mul_le_mul_left h5 (pow_pos hL d)
  -- let L → ∞
  have hlim : Tendsto (fun L : ℝ => (∏ k, (1 / (b k - a k) + 1 / L)) * ((S.card : ℝ) + 1)) atTop
      (𝓝 ((∏ k, (1 / (b k - a k) + 0)) * ((S.card : ℝ) + 1))) := by
    refine Tendsto.mul_const _ (tendsto_finsetProd _ fun k _ => ?_)
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hfin := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun L hL0 => hL L hL0)
  simp only [add_zero] at hfin
  rw [Finset.prod_div_distrib, Finset.prod_const_one] at hfin
  have hpw : 0 < ∏ k, (b k - a k) := Finset.prod_pos fun k _ => hw k
  have e : nu nm * (∏ k, (b k - a k)) * (M / ε) ^ d =
      nu nm / (ε / M) ^ d * ∏ k, (b k - a k) := by
    rw [div_pow, div_pow]
    have h1 := (pow_pos hε d).ne'
    have h2 := (pow_pos hM d).ne'
    field_simp
  rw [e]
  calc nu nm / (ε / M) ^ d * ∏ k, (b k - a k)
      ≤ 1 / (∏ k, (b k - a k)) * ((S.card : ℝ) + 1) * ∏ k, (b k - a k) :=
        mul_le_mul_of_nonneg_right hfin hpw.le
    _ = (S.card : ℝ) + 1 := by field_simp

end CoveringDensity

