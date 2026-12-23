import Mathlib

/-! # The covering density ν of the unit d1-ball

`ncov d T` = least number of closed unit d1-balls (centres anywhere in ℝ^d) covering [0,T]^d,
`nu d` = inf_{T>0} ncov d T / T^d.  Main results: `covering_constant` and `nu_one`, `nu_two`. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

/-- the ℓ¹ distance on ℝ^d = Fin d → ℝ -/
def d1 {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ k, |x k - y k|

/-- the cube [0,T]^d -/
def cube (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) := {x | ∀ k, 0 ≤ x k ∧ x k ≤ T}

/-- the closed unit d1-balls with centres in `C` cover [0,T]^d -/
def IsCover (d : ℕ) (T : ℝ) (C : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ cube d T, ∃ c ∈ C, d1 x c ≤ 1

/-- n(T): the least number of closed unit d1-balls covering [0,T]^d -/
noncomputable def ncov (d : ℕ) (T : ℝ) : ℕ := sInf {N | ∃ C, IsCover d T C ∧ C.card = N}

/-- ν = inf_{T>0} n(T)/T^d -/
noncomputable def nu (d : ℕ) : ℝ := ⨅ T : Ioi (0 : ℝ), (ncov d T : ℝ) / (T : ℝ) ^ d

theorem d1_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ d1 x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem d1_comm {d : ℕ} (x y : Fin d → ℝ) : d1 x y = d1 y x := by
  unfold d1; congr 1; ext k; rw [abs_sub_comm]

theorem d1_triangle {d : ℕ} (x y z : Fin d → ℝ) : d1 x z ≤ d1 x y + d1 y z := by
  unfold d1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _

theorem d1_sub {d : ℕ} (x y c : Fin d → ℝ) : d1 (x - c) (y - c) = d1 x y := by
  unfold d1; congr 1; ext k; simp

/-- tiling: a cover of [0,T]^d gives a cover of [0,S]^d with ⌈S/T⌉^d times as many balls -/
theorem cover_tile {d : ℕ} {S T : ℝ} (hT : 0 < T) (hS : 0 < S) {C0 : Finset (Fin d → ℝ)}
    (h0 : IsCover d T C0) :
    ∃ C, IsCover d S C ∧ C.card ≤ (⌈S / T⌉₊) ^ d * C0.card := by
  classical
  set m := ⌈S / T⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    rw [hm]; exact (Nat.ceil_pos.2 (div_pos hS hT)).ne')
  let F : (Fin d → Fin m) × (Fin d → ℝ) → (Fin d → ℝ) := fun p k => p.2 k + T * (p.1 k : ℕ)
  refine ⟨(Finset.univ ×ˢ C0).image F, ?_, ?_⟩
  · intro x hx
    -- coordinate index j_k = min(⌊x_k/T⌋, m-1)
    let j : Fin d → Fin m := fun k => ⟨min ⌊x k / T⌋₊ (m - 1), by omega⟩
    let y : Fin d → ℝ := fun k => x k - T * (j k : ℕ)
    have hy : y ∈ cube d T := by
      intro k
      have hxk := hx k
      simp only [y, j]
      by_cases hc : ⌊x k / T⌋₊ ≤ m - 1
      · rw [min_eq_left hc]
        have h1 : (⌊x k / T⌋₊ : ℝ) ≤ x k / T := Nat.floor_le (div_nonneg hxk.1 hT.le)
        have h2 : x k / T < ⌊x k / T⌋₊ + 1 := Nat.lt_floor_add_one _
        rw [le_div_iff₀ hT] at h1; rw [div_lt_iff₀ hT] at h2
        constructor <;> nlinarith
      · push Not at hc
        rw [min_eq_right hc.le]
        have h1 : ((m - 1 : ℕ) : ℝ) + 1 ≤ ⌊x k / T⌋₊ := by exact_mod_cast hc
        have h3 : (⌊x k / T⌋₊ : ℝ) ≤ x k / T := Nat.floor_le (div_nonneg hxk.1 hT.le)
        have h4 : S / T ≤ m := Nat.le_ceil _
        have h5 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm1]; simp
        rw [h5] at h1
        have h6 : x k / T ≤ S / T := div_le_div_of_nonneg_right hxk.2 hT.le
        have h7 : x k / T = m := by linarith
        rw [div_eq_iff hT.ne'] at h7
        rw [h5, h7]; constructor <;> nlinarith
    obtain ⟨c, hc, hdc⟩ := h0 y hy
    refine ⟨F (j, c), Finset.mem_image.2 ⟨(j, c), by simp [hc], rfl⟩, ?_⟩
    have : d1 x (F (j, c)) = d1 y c := by
      unfold d1; congr 1; ext k; simp only [F, y]; congr 1; ring
    rw [this]; exact hdc
  · calc ((Finset.univ ×ˢ C0).image F).card ≤ (Finset.univ ×ˢ C0).card := Finset.card_image_le
      _ = m ^ d * C0.card := by simp [Finset.card_product]

theorem cover_exists (d : ℕ) (T : ℝ) : ∃ C, IsCover d T C := by
  classical
  have base : IsCover d (1 / ((d : ℝ) + 1)) {0} := by
    intro x hx
    refine ⟨0, Finset.mem_singleton_self _, ?_⟩
    unfold d1
    calc ∑ k, |x k - (0 : Fin d → ℝ) k| ≤ ∑ _k : Fin d, 1 / ((d : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [Pi.zero_apply, sub_zero]; rw [abs_of_nonneg (hx k).1]; exact (hx k).2
      _ = d / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨{0}, fun x hx => base x fun k => ⟨(hx k).1, ?_⟩⟩
    have := (hx k).2; have : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨C, hC, -⟩ := cover_tile (by positivity) hT base
    exact ⟨C, hC⟩

theorem ncov_spec (d : ℕ) (T : ℝ) : ∃ C, IsCover d T C ∧ C.card = ncov d T := by
  obtain ⟨C, hC⟩ := cover_exists d T
  exact Nat.sInf_mem (s := {N | ∃ C, IsCover d T C ∧ C.card = N}) ⟨C.card, C, hC, rfl⟩

theorem ncov_le {d : ℕ} {T : ℝ} {C : Finset (Fin d → ℝ)} (h : IsCover d T C) : ncov d T ≤ C.card :=
  Nat.sInf_le ⟨C, h, rfl⟩

theorem ncov_mono {d : ℕ} {S T : ℝ} (h : S ≤ T) : ncov d S ≤ ncov d T := by
  obtain ⟨C, hC, hc⟩ := ncov_spec d T
  rw [← hc]; exact ncov_le fun x hx => hC x fun k => ⟨(hx k).1, (hx k).2.trans h⟩

/-- n(S) ≤ ⌈S/T⌉^d n(T) -/
theorem ncov_tile {d : ℕ} {S T : ℝ} (hT : 0 < T) (hS : 0 < S) :
    ncov d S ≤ (⌈S / T⌉₊) ^ d * ncov d T := by
  obtain ⟨C0, h0, hc0⟩ := ncov_spec d T
  obtain ⟨C, hC, hcard⟩ := cover_tile hT hS h0
  rw [← hc0]; exact (ncov_le hC).trans hcard

/-- n(S) ≤ (S/T+1)^d n(T) -/
theorem ncov_tile_real {d : ℕ} {S T : ℝ} (hT : 0 < T) (hS : 0 < S) :
    (ncov d S : ℝ) ≤ (S / T + 1) ^ d * ncov d T := by
  have h := ncov_tile (d := d) hT hS
  have h' : (ncov d S : ℝ) ≤ ((⌈S / T⌉₊ : ℕ) : ℝ) ^ d * ncov d T := by exact_mod_cast h
  refine h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity))
  exact (Nat.ceil_lt_add_one (div_nonneg hS.le hT.le)).le

/-- n(kT) ≤ k^d n(T) for integers k ≥ 1 -/
theorem ncov_mul {d : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ncov d (k * T) ≤ k ^ d * ncov d T := by
  have h := ncov_tile (d := d) hT (S := k * T) (by positivity)
  rwa [mul_div_assoc, div_self hT.ne', mul_one, Nat.ceil_natCast] at h

/-! ### Volume lower bound -/

theorem volume_d1_ball {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) :
    volume {x : Fin d → ℝ | d1 x c ≤ 1} = ENNReal.ofReal (2 ^ d / (d.factorial : ℝ)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hset : {x : Fin d → ℝ | d1 x c ≤ 1} =
      (fun x => x + (-c)) ⁻¹' {x : Fin d → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
    ext x; simp [d1, sub_eq_add_neg]
  rw [hset, measure_preimage_add_right, volume_sum_rpow_le (Fin d) le_rfl 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin, div_one]
  congr 1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
    show ((d : ℝ) + 1) = ((d : ℕ) : ℝ) + 1 from rfl, Real.Gamma_nat_eq_factorial]

theorem volume_cube (d : ℕ) {T : ℝ} (hT : 0 ≤ T) : volume (cube d T) = ENNReal.ofReal (T ^ d) := by
  have : cube d T = Set.Icc (0 : Fin d → ℝ) (fun _ => T) := by
    ext x; simp [cube, Pi.le_def, forall_and]
  rw [this, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hT]

/-- T^d ≤ n(T) · 2^d/d! -/
theorem ncov_volume {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 ≤ T) :
    T ^ d ≤ ncov d T * (2 ^ d / (d.factorial : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := ncov_spec d T
  have hsub : cube d T ⊆ ⋃ c ∈ C, {x | d1 x c ≤ 1} := by
    intro x hx; obtain ⟨c, hcC, h⟩ := hC x hx; exact mem_biUnion hcC h
  have h1 := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le C _)
  rw [volume_cube d hT] at h1
  simp only [volume_d1_ball hd, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hc] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

theorem ratio_ge {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) :
    (d.factorial : ℝ) / 2 ^ d ≤ (ncov d T : ℝ) / T ^ d := by
  have h := ncov_volume hd hT.le
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [div_le_div_iff₀ h2 (by positivity)]
  rw [mul_div_assoc'] at h
  rw [le_div_iff₀ hf] at h
  linarith

theorem bdd_ratio (d : ℕ) : BddBelow (range fun T : Ioi (0 : ℝ) => (ncov d T : ℝ) / (T : ℝ) ^ d) :=
  ⟨0, by rintro _ ⟨T, rfl⟩; exact div_nonneg (by positivity) (pow_nonneg T.2.le _)⟩

theorem nu_le {d : ℕ} {T : ℝ} (hT : 0 < T) : nu d ≤ (ncov d T : ℝ) / T ^ d :=
  ciInf_le (bdd_ratio d) (⟨T, hT⟩ : Ioi (0 : ℝ))

theorem nu_ge {d : ℕ} (hd : 1 ≤ d) : (d.factorial : ℝ) / 2 ^ d ≤ nu d :=
  le_ciInf fun T => ratio_ge hd T.2

theorem nu_pos {d : ℕ} (hd : 1 ≤ d) : 0 < nu d := by
  have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  exact lt_of_lt_of_le (by positivity) (nu_ge hd)

/-- ν = lim_{T→∞} n(T)/T^d -/
theorem tendsto_nu {d : ℕ} (_hd : 1 ≤ d) :
    Tendsto (fun T : ℝ => (ncov d T : ℝ) / T ^ d) atTop (𝓝 (nu d)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact lt_of_lt_of_le ha (nu_le hT)
  · intro b hb
    obtain ⟨⟨T0, hT0⟩, hlt⟩ := exists_lt_of_ciInf_lt (show nu d < b from hb)
    simp only at hlt
    have hT0' : (0 : ℝ) < T0 := hT0
    -- (1/T0 + 1/S)^d n(T0) → n(T0)/T0^d < b
    have hlim : Tendsto (fun S : ℝ => (1 / T0 + 1 / S) ^ d * ncov d T0) atTop
        (𝓝 ((1 / T0 + 0) ^ d * ncov d T0)) := by
      refine ((tendsto_const_nhds.add ?_).pow d).mul_const _
      have := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
      refine this.congr fun x => ?_
      simp
    have hval : (1 / T0 + 0) ^ d * ncov d T0 = (ncov d T0 : ℝ) / T0 ^ d := by
      rw [add_zero, div_pow, one_pow]; ring
    rw [hval] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with S hS hS0
    refine lt_of_le_of_lt ?_ hS
    have h := ncov_tile_real (d := d) hT0' hS0
    rw [div_le_iff₀ (by positivity)]
    calc (ncov d S : ℝ) ≤ (S / T0 + 1) ^ d * ncov d T0 := h
      _ = (1 / T0 + 1 / S) ^ d * ncov d T0 * S ^ d := by
        rw [mul_comm _ (S ^ d), ← mul_assoc, ← mul_pow]; congr 2; field_simp

/-! ### d = 1 and d = 2 -/

theorem nu_one : nu 1 = 1 / 2 := by
  apply le_antisymm
  · have h : ncov 1 2 ≤ 1 := by
      have : IsCover 1 2 {fun _ => 1} := by
        intro x hx
        refine ⟨_, Finset.mem_singleton_self _, ?_⟩
        simp only [d1, Fin.sum_univ_one]
        have := hx 0; rw [abs_le]; constructor <;> linarith
      simpa using ncov_le this
    have h' : (ncov 1 2 : ℝ) ≤ 1 := by exact_mod_cast h
    refine (nu_le (by norm_num : (0 : ℝ) < 2)).trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have := nu_ge (d := 1) le_rfl; simpa using this

/-- the checkerboard cover of [0,2k]^2 by 2(k+1)^2 diamonds -/
theorem ncov_two_le (k : ℕ) : ncov 2 (2 * k) ≤ 2 * (k + 1) ^ 2 := by
  classical
  let C : Finset (Fin 2 → ℝ) :=
    (Finset.image (fun p : ℕ × ℕ => ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ)]) (Finset.range (k + 1) ×ˢ Finset.range (k + 1)))
    ∪ (Finset.image (fun p : ℕ × ℕ => ![2 * (p.1 : ℝ) + 1, 2 * (p.2 : ℝ) + 1])
        (Finset.range (k + 1) ×ˢ Finset.range (k + 1)))
  have hcard : C.card ≤ 2 * (k + 1) ^ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.range (k + 1) ×ˢ Finset.range (k + 1))
      (f := fun p : ℕ × ℕ => ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ)])
    have h2 := Finset.card_image_le (s := Finset.range (k + 1) ×ˢ Finset.range (k + 1))
      (f := fun p : ℕ × ℕ => ![2 * (p.1 : ℝ) + 1, 2 * (p.2 : ℝ) + 1])
    simp only [Finset.card_product, Finset.card_range] at h1 h2
    nlinarith
  refine le_trans (ncov_le (C := C) ?_) hcard
  intro x hx
  have hx0 := hx 0; have hx1 := hx 1
  set s := x 0 + x 1; set t := x 0 - x 1
  set p := ⌊(s + 1) / 2⌋; set q := ⌊(t + 1) / 2⌋
  have hp1 : (p : ℝ) ≤ (s + 1) / 2 := Int.floor_le _
  have hp2 : (s + 1) / 2 < p + 1 := Int.lt_floor_add_one _
  have hq1 : (q : ℝ) ≤ (t + 1) / 2 := Int.floor_le _
  have hq2 : (t + 1) / 2 < q + 1 := Int.lt_floor_add_one _
  set i := p + q; set j := p - q
  have hi : ((i : ℤ) : ℝ) = p + q := by simp [i]
  have hj : ((j : ℤ) : ℝ) = p - q := by simp [j]
  -- the distance to (i, j)
  have hdist : |x 0 - i| + |x 1 - j| ≤ 1 := by
    rw [hi, hj]
    have e0 : x 0 - (p + q) = ((s - 2 * p) + (t - 2 * q)) / 2 := by simp only [s, t]; ring
    have e1 : x 1 - (p - q) = ((s - 2 * p) - (t - 2 * q)) / 2 := by simp only [s, t]; ring
    rw [e0, e1]
    have ha1 : -1 ≤ s - 2 * p := by linarith
    have ha2 : s - 2 * p < 1 := by linarith
    have hb1 : -1 ≤ t - 2 * q := by linarith
    have hb2 : t - 2 * q < 1 := by linarith
    set a := s - 2 * p; set b := t - 2 * q
    rcases abs_cases ((a + b) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases ((a - b) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> linarith
  have hi0 : 0 ≤ i := by
    have : (-1 : ℝ) < i := by rw [hi]; linarith
    have : (-1 : ℤ) < i := by exact_mod_cast this
    omega
  have hik : i ≤ 2 * k + 1 := by
    have : (i : ℝ) < 2 * k + 2 := by rw [hi]; linarith
    have : i < 2 * (k : ℤ) + 2 := by exact_mod_cast this
    omega
  have hj0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by rw [hj]; linarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have hjk : j ≤ 2 * k + 1 := by
    have : (j : ℝ) < 2 * k + 2 := by rw [hj]; linarith
    have : j < 2 * (k : ℤ) + 2 := by exact_mod_cast this
    omega
  have hij : i - j = 2 * q := by simp only [i, j]; ring
  have hfin : d1 x ![(i : ℝ), (j : ℝ)] ≤ 1 := by
    simp only [d1, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hdist
  rcases Int.emod_two_eq_zero_or_one i with hr | hr
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, i = 2 * a := ⟨(i / 2).toNat, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, j = 2 * b := ⟨(j / 2).toNat, by omega⟩
    refine ⟨![2 * (a : ℝ), 2 * (b : ℝ)], Finset.mem_union_left _ (Finset.mem_image.2 ⟨(a, b), ?_, rfl⟩), ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · convert hfin using 3 <;> simp [ha, hb]
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, i = 2 * a + 1 := ⟨(i / 2).toNat, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, j = 2 * b + 1 := ⟨(j / 2).toNat, by omega⟩
    refine ⟨![2 * (a : ℝ) + 1, 2 * (b : ℝ) + 1],
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), ?_, rfl⟩), ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · convert hfin using 3 <;> simp [ha, hb]

theorem nu_two : nu 2 = 1 / 2 := by
  apply le_antisymm
  · -- ν ≤ 2(k+1)^2/(2k)^2 → 1/2
    have hle : ∀ k : ℕ, 1 ≤ k → nu 2 ≤ (1 / 2) * (1 + 1 / (k : ℝ)) ^ 2 := by
      intro k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      refine (nu_le (by positivity : (0 : ℝ) < 2 * k)).trans ?_
      have h : (ncov 2 (2 * k) : ℝ) ≤ 2 * (k + 1) ^ 2 := by exact_mod_cast ncov_two_le k
      rw [div_le_iff₀ (by positivity)]
      calc (ncov 2 (2 * k) : ℝ) ≤ 2 * (k + 1) ^ 2 := h
        _ = (1 / 2) * (1 + 1 / (k : ℝ)) ^ 2 * (2 * k) ^ 2 := by field_simp
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (1 + 1 / (k : ℝ)) ^ 2) atTop (𝓝 ((1 / 2) * (1 + 0) ^ 2)) :=
      ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul _
    simp only [add_zero, one_pow, mul_one] at hlim
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩)
  · have := nu_ge (d := 2) (by norm_num); norm_num [Nat.factorial] at this ⊢; linarith

/-- **Covering constant.** ν = lim_{T→∞} n(T)/T^d, 0 < ν (< ∞ as ν is a real number), ν ≥ d!/2^d, and the
monotonicity / sub-multiplicativity facts used in the proof. -/
theorem covering_constant {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun T : ℝ => (ncov d T : ℝ) / T ^ d) atTop (𝓝 (nu d)) ∧ 0 < nu d ∧
      (d.factorial : ℝ) / 2 ^ d ≤ nu d ∧
      (∀ S T : ℝ, S ≤ T → ncov d S ≤ ncov d T) ∧
      (∀ T : ℝ, 0 < T → ∀ k : ℕ, 1 ≤ k → ncov d (k * T) ≤ k ^ d * ncov d T) ∧
      (∀ S T : ℝ, 0 < T → 0 < S → (ncov d S : ℝ) ≤ (S / T + 1) ^ d * ncov d T) :=
  ⟨tendsto_nu hd, nu_pos hd, nu_ge hd, fun _ _ h => ncov_mono h, fun _ hT _ hk => ncov_mul hT hk,
    fun _ _ hT hS => ncov_tile_real hT hS⟩


/-! ## Analytic infrastructure -/

/-- partial derivative ∂_k f(x) -/
noncomputable def pd {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (k : Fin d) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- standing hypotheses of the setting (d ≥ 1, D = Π[a_k,b_k], f, M, K) -/
structure Hyp (d : ℕ) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M K : ℝ) : Prop where
  hd : 1 ≤ d
  hab : ∀ k, a k < b k
  hM : 0 < M
  hK : 0 ≤ K
  diff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U
  lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * d1 x y
  grad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ k, |pd f x k - pd f y k| ≤ K * d1 x y
  argmin : ∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)

theorem dist_le_d1 {d : ℕ} (x y : Fin d → ℝ) : dist x y ≤ d1 x y := by
  refine (dist_pi_le_iff (d1_nonneg x y)).2 fun k => ?_
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun k => |x k - y k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem d1_le_dist {d : ℕ} (x y : Fin d → ℝ) : d1 x y ≤ d * dist x y := by
  unfold d1
  calc ∑ k, |x k - y k| ≤ ∑ _k : Fin d, dist x y := Finset.sum_le_sum fun k _ => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist x y k
    _ = d * dist x y := by simp

theorem continuous_d1 {d : ℕ} (y : Fin d → ℝ) : Continuous fun x : Fin d → ℝ => d1 x y := by
  unfold d1; fun_prop

theorem d1_segment {d : ℕ} (x y z : Fin d → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    d1 (y + t • (x - y)) z ≤ (1 - t) * d1 y z + t * d1 x z := by
  unfold d1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have : y k + t * (x k - y k) - z k = (1 - t) * (y k - z k) + t * (x k - z k) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]

theorem d1_smul_sub {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) : d1 (y + t • (x - y)) y = |t| * d1 x y := by
  unfold d1; rw [Finset.mul_sum]; congr 1; ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]

theorem segment_mem {d : ℕ} {a b x y : Fin d → ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : y + t • (x - y) ∈ Icc a b := by
  have : y + t • (x - y) = (1 - t) • y + t • x := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [this]
  exact (convex_Icc a b) hy hx (by linarith) ht0 (by ring)

theorem fderiv_eq_sum {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z v : Fin d → ℝ) :
    fderiv ℝ f z v = ∑ k, v k * pd f z k := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k (1 : ℝ) : Fin d → ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [pd, map_smul]

theorem abs_fderiv_le {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z v : Fin d → ℝ) {L : ℝ}
    (hL : ∀ k, |pd f z k| ≤ L) : |fderiv ℝ f z v| ≤ L * d1 v 0 := by
  rw [fderiv_eq_sum]
  unfold d1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, Pi.zero_apply, sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right (hL k) (abs_nonneg _)

theorem d1_sub_zero {d : ℕ} (x y : Fin d → ℝ) : d1 (x - y) 0 = d1 x y := by
  unfold d1; simp

section Analysis

variable {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

theorem Hyp.contOn (h : Hyp d a b f M K) : ContinuousOn f (Icc a b) := by
  obtain ⟨U, -, hDU, hf⟩ := h.diff
  exact (hf.mono hDU).continuousOn

theorem Hyp.diffAt (h : Hyp d a b f M K) {x : Fin d → ℝ} (hx : x ∈ Icc a b) :
    DifferentiableAt ℝ f x := by
  obtain ⟨U, hU, hDU, hf⟩ := h.diff
  exact hf.differentiableAt (hU.mem_nhds (hDU hx))

theorem Hyp.nonempty (h : Hyp d a b f M K) : (Icc a b).Nonempty :=
  nonempty_Icc.2 fun k => (h.hab k).le

theorem Hyp.exists_min (h : Hyp d a b f M K) : ∃ x0 ∈ Icc a b, ∀ y ∈ Icc a b, f x0 ≤ f y :=
  isCompact_Icc.exists_isMinOn h.nonempty h.contOn

theorem sInf_eq_of_min {x0 : Fin d → ℝ} (hx0 : x0 ∈ Icc a b) (hmin : ∀ y ∈ Icc a b, f x0 ≤ f y) :
    sInf (f '' Icc a b) = f x0 := by
  refine IsLeast.csInf_eq ⟨mem_image_of_mem f hx0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩; exact hmin y hy

theorem Hyp.m_le (h : Hyp d a b f M K) {y : Fin d → ℝ} (hy : y ∈ Icc a b) :
    sInf (f '' Icc a b) ≤ f y := by
  obtain ⟨x0, hx0, hmin⟩ := h.exists_min
  rw [sInf_eq_of_min hx0 hmin]; exact hmin y hy

/-- the set X* of minimizers -/
def Xstar (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ Icc a b ∧ ∀ y ∈ Icc a b, f x ≤ f y}

theorem Hyp.m_eq (_h : Hyp d a b f M K) {x : Fin d → ℝ} (hx : x ∈ Xstar a b f) :
    sInf (f '' Icc a b) = f x := sInf_eq_of_min hx.1 hx.2

theorem Hyp.fderiv_zero (h : Hyp d a b f M K) {x : Fin d → ℝ} (hx : x ∈ Xstar a b f) :
    fderiv ℝ f x = 0 := by
  have hint := h.argmin x hx.1 hx.2
  have : IsLocalMin f x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy using hx.2 y hy
  exact this.fderiv_eq_zero

theorem Hyp.pd_le (h : Hyp d a b f M K) {x : Fin d → ℝ} (hx : x ∈ Xstar a b f) {z : Fin d → ℝ}
    (hz : z ∈ Icc a b) (k : Fin d) : |pd f z k| ≤ K * d1 z x := by
  have := h.grad z hz x hx.1 k
  rwa [show pd f x k = 0 by simp [pd, h.fderiv_zero hx], sub_zero] at this

theorem Hyp.seg_deriv (h : Hyp d a b f M K) {x y : Fin d → ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (fderiv ℝ f (y + t • (x - y)) (x - y)) t := by
  have hd := (h.diffAt (segment_mem hx hy ht0 ht1)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
    simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  exact hd.comp_hasDerivAt t hl

/-- mean value inequality with a coordinatewise slope bound -/
theorem Hyp.mv (h : Hyp d a b f M K) {x y : Fin d → ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {L : ℝ}
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, |pd f (y + t • (x - y)) k| ≤ L) : |f x - f y| ≤ L * d1 x y := by
  set g : ℝ → ℝ := fun t => f (y + t • (x - y))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (fderiv ℝ f (y + t • (x - y)) (x - y)) t :=
    fun t ht => h.seg_deriv hx hy ht.1 ht.2
  have hcont : ContinuousOn g (Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 1)) := fun t ht =>
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbound : ∀ t ∈ interior (Icc (0 : ℝ) 1), |deriv g t| ≤ L * d1 x y := by
    intro t ht
    rw [(hderiv t (interior_subset ht)).deriv, ← d1_sub_zero]
    exact abs_fderiv_le f _ _ (hL t (interior_subset ht))
  have h1 := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun t ht => (abs_le.1 (hbound t ht)).2) 0 (by simp) 1 (by simp) zero_le_one
  have h2 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun t ht => (abs_le.1 (hbound t ht)).1) 0 (by simp) 1 (by simp) zero_le_one
  have e1 : g 1 = f x := by simp [g]
  have e0 : g 0 = f y := by simp [g]
  rw [e1, e0] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- e(z) ≤ K d1(z,x*)²/2 -/
theorem Hyp.quad (h : Hyp d a b f M K) {x : Fin d → ℝ} (hx : x ∈ Xstar a b f) {z : Fin d → ℝ}
    (hz : z ∈ Icc a b) : f z - f x ≤ K / 2 * d1 z x ^ 2 := by
  set g : ℝ → ℝ := fun t => f (x + t • (z - x)) - K / 2 * d1 z x ^ 2 * t ^ 2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (fderiv ℝ f (x + t • (z - x)) (z - x) -
      K / 2 * d1 z x ^ 2 * (2 * t)) t := by
    intro t ht
    have h1 := h.seg_deriv hz hx.1 ht.1 ht.2
    have h2 := ((hasDerivAt_pow 2 t).const_mul (K / 2 * d1 z x ^ 2))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn g (Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc 0 1)) := fun t ht =>
    (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have hseg := segment_mem hz hx.1 ht'.1 ht'.2
    have hb : ∀ k, |pd f (x + t • (z - x)) k| ≤ K * (t * d1 z x) := by
      intro k
      refine (h.pd_le hx hseg k).trans (mul_le_mul_of_nonneg_left ?_ h.hK)
      rw [d1_smul_sub, abs_of_nonneg ht'.1]
    have := abs_fderiv_le f _ (z - x) hb
    rw [d1_sub_zero] at this
    have := (abs_le.1 this).2
    nlinarith [d1_nonneg z x]
  have := hanti (by simp) (by simp) (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [g, one_smul, add_sub_cancel, zero_smul, add_zero, one_pow, mul_one] at this
  simp at this
  linarith

/-- slope bound near a minimizer -/
theorem Hyp.slope (h : Hyp d a b f M K) {xs : Fin d → ℝ} (hxs : xs ∈ Xstar a b f) {x y : Fin d → ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {r : ℝ} (hxr : d1 x xs ≤ r) (hyr : d1 y xs ≤ r) :
    |f x - f y| ≤ K * r * d1 x y := by
  refine h.mv hx hy fun t ht k => ?_
  refine (h.pd_le hxs (segment_mem hx hy ht.1 ht.2) k).trans (mul_le_mul_of_nonneg_left ?_ h.hK)
  refine (d1_segment x y xs ht.1 ht.2).trans ?_
  nlinarith [ht.1, ht.2]

/-- there is r0 > 0 such that every d1-ball of radius r0 around a minimizer lies in D -/
theorem Hyp.exists_ball (h : Hyp d a b f M K) :
    ∃ r0 > 0, ∀ xs ∈ Xstar a b f, ∀ x, d1 x xs < r0 → x ∈ Icc a b := by
  have hcomp : IsCompact (Xstar a b f) := by
    obtain ⟨x0, hx0, hmin⟩ := h.exists_min
    have : Xstar a b f = Icc a b ∩ f ⁻¹' Iic (f x0) := by
      ext x; simp only [Xstar, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨hx, hm⟩; exact ⟨hx, hm x0 hx0⟩
      · rintro ⟨hx, hm⟩; exact ⟨hx, fun y hy => hm.trans (hmin y hy)⟩
    rw [this]
    exact isCompact_Icc.of_isClosed_subset
      (h.contOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_thickening_subset_open isOpen_interior
    (fun x hx => h.argmin x hx.1 hx.2)
  refine ⟨δ, hδ, fun xs hxs x hx => interior_subset (hsub ?_)⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨xs, hxs, lt_of_le_of_lt (dist_le_d1 x xs) hx⟩

end Analysis

theorem d1_self {d : ℕ} (x : Fin d → ℝ) : d1 x x = 0 := by simp [d1]

theorem d1_smul_sub' {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) :
    d1 x (y + t • (x - y)) = |1 - t| * d1 x y := by
  unfold d1; rw [Finset.mul_sum]; congr 1; ext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← abs_mul]; congr 1; ring

theorem exists_pos_le_finset {ι : Type*} (S : Finset ι) (g : ι → ℝ) (hg : ∀ s ∈ S, 0 < g s) :
    ∃ γ > 0, ∀ s ∈ S, γ ≤ g s := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨1, one_pos, by simp [hS]⟩
  · exact ⟨S.inf' hS g, (Finset.lt_inf'_iff hS).2 hg, fun s hs => Finset.inf'_le g hs⟩

/-- property (G) -/
def PropG {d : ℕ} (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε : ℝ) (S : Finset (Fin d → ℝ))
    (xh : Fin d → ℝ) : Prop :=
  ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
    (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε

section PartB

variable {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

/-- Step 1: (G) implies that the balls {M d1(x,s) ≤ e(s)+ε}, s ∈ S ∪ {x̂}, cover D -/
theorem step1 (h : Hyp d a b f M K) {ε : ℝ} {S : Finset (Fin d → ℝ)} {xh : Fin d → ℝ}
    (hε : 0 < ε) (hxh : xh ∈ Icc a b) (hG : PropG a b f M ε S xh) :
    ∀ y ∈ Icc a b, ∃ s ∈ insert xh S, M * d1 y s ≤ f s - sInf (f '' Icc a b) + ε := by
  classical
  intro y hy
  set m := sInf (f '' Icc a b)
  by_contra hne
  push Not at hne
  obtain ⟨γ, hγ, hγS⟩ := exists_pos_le_finset S (fun s => M * d1 y s - (f s - m + ε))
    (fun s hs => by have := hne s (Finset.mem_insert_of_mem hs); linarith)
  set κ := ε + γ
  set u : (Fin d → ℝ) → ℝ := fun z => min (f z) (m - κ + M * d1 z y)
  have hlip : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, |u x - u z| ≤ M * d1 x z := by
    intro x hx z hz
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h.lip x hx z hz) ?_)
    have e : m - κ + M * d1 x y - (m - κ + M * d1 z y) = M * (d1 x y - d1 z y) := by ring
    rw [e, abs_mul, abs_of_pos h.hM]
    refine mul_le_mul_of_nonneg_left ?_ h.hM.le
    rw [abs_le]; constructor
    · have := d1_triangle z x y; rw [d1_comm z x] at this; linarith
    · linarith [d1_triangle x z y]
  have hS : ∀ s ∈ S, u s = f s := by
    intro s hs
    refine min_eq_left ?_
    have := hγS s hs; rw [d1_comm s y]; linarith
  have hG' := hG u hlip hS y hy
  have huy : u y = m - κ := by
    simp only [u, d1_self, mul_zero, add_zero]
    exact min_eq_right (by linarith [h.m_le hy])
  have h1 : m - κ + ε < f xh := by linarith [h.m_le hxh]
  have h2 : ε < M * d1 xh y := by
    have := hne xh (Finset.mem_insert_self _ _); rw [d1_comm] at this; linarith [h.m_le hxh]
  have : m - κ + ε < u xh := lt_min h1 (by linarith)
  linarith

/-- Step 2 (localization) -/
theorem step2 (h : Hyp d a b f M K) {xs : Fin d → ℝ} (hxs : xs ∈ Xstar a b f) {α q ε : ℝ}
    (hα : 0 < α) (hq : q ≤ 1 / 2) (hKα : K * α ≤ q * M) (hε : ε ≤ M * α / 8)
    {x s : Fin d → ℝ} (hx : x ∈ Icc a b) (hxα : d1 x xs ≤ α / 8) (hs : s ∈ Icc a b)
    (hsx : M * d1 s x ≤ f s - sInf (f '' Icc a b) + ε) :
    d1 s xs < α ∧ |f s - f x| ≤ q * M * d1 s x := by
  have hm := h.m_eq hxs
  rw [hm] at hsx
  have hM := h.hM
  have hsα : d1 s xs < α := by
    by_contra hge
    push Not at hge
    set Ds := d1 s xs
    have hDs : 0 < Ds := lt_of_lt_of_le hα hge
    set t := α / Ds
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [div_le_one hDs]; exact hge
    set w := xs + t • (s - xs)
    have hw : w ∈ Icc a b := segment_mem hs hxs.1 ht0 ht1
    have hwx : d1 w xs = α := by
      rw [d1_smul_sub, abs_of_nonneg ht0]; show α / Ds * Ds = α; field_simp
    have hsw : d1 s w = Ds - α := by
      rw [d1_smul_sub', abs_of_nonneg (by linarith)]; show (1 - α / Ds) * Ds = Ds - α; field_simp
    have hq1 := h.quad hxs hw
    rw [hwx] at hq1
    have hl := h.lip s hs w hw
    rw [hsw] at hl
    have htri : Ds ≤ d1 s x + d1 x xs := d1_triangle s x xs
    have hKa : K * α ^ 2 ≤ q * M * α := by nlinarith
    have := (abs_le.1 hl).2
    have i1 : M * Ds ≤ M * d1 s x + M * d1 x xs := by nlinarith
    have i2 : M * d1 x xs ≤ M * (α / 8) := mul_le_mul_of_nonneg_left hxα hM.le
    have i3 : q * M * α ≤ 1 / 2 * M * α := by
      have : 0 < M * α := mul_pos hM hα
      nlinarith
    have i4 : M * (Ds - α) = M * Ds - M * α := by ring
    nlinarith [mul_pos hM hα]
  refine ⟨hsα, ?_⟩
  have hsl := h.slope hxs hs hx (le_max_left (d1 s xs) (d1 x xs)) (le_max_right _ _)
  refine hsl.trans (mul_le_mul_of_nonneg_right ?_ (d1_nonneg _ _))
  have : max (d1 s xs) (d1 x xs) ≤ α := max_le hsα.le (by linarith)
  nlinarith [h.hK]

end PartB


section PartB2

variable {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

/-- R_ε(x) = (e(x)+ε)/M -/
noncomputable def Rf (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε : ℝ) (x : Fin d → ℝ) : ℝ :=
  (f x - sInf (f '' Icc a b) + ε) / M

/-- λ = (1+η)/(1−η) -/
noncomputable def lam (η : ℝ) : ℝ := (1 + η) / (1 - η)

/-- the set V = {y ∈ D : d1(y, X*) < α/16} -/
def Vset (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (α : ℝ) : Set (Fin d → ℝ) :=
  Icc a b ∩ {y | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16}

/-- the measurable set C_s ⊇ {y ∈ V : ball_s meets Q_y} -/
def Cset (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε α T η : ℝ) (s : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  Vset a b f α ∩ (Icc a b ∩ {y | Rf a b f M ε s / lam η ≤ Rf a b f M ε y}) ∩
    {y | ∀ k, s k - (T + lam η) * lam η * Rf a b f M ε s ≤ y k ∧
      y k ≤ s k + lam η ^ 2 * Rf a b f M ε s}

theorem Hyp.Rf_pos (h : Hyp d a b f M K) {ε : ℝ} (hε : 0 < ε) {x : Fin d → ℝ} (hx : x ∈ Icc a b) :
    0 < Rf a b f M ε x := by
  unfold Rf; have := h.m_le hx; have := h.hM
  apply div_pos _ this; linarith

theorem lam_ge_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) : 1 ≤ lam η := by
  unfold lam; rw [le_div_iff₀ (by linarith)]; linarith

theorem lam_mul {η : ℝ} (h1 : η < 1) : lam η * (1 - η) = 1 + η := by
  unfold lam; field_simp [show (1 - η) ≠ 0 by linarith]

open Classical in
/-- Steps 1–3: every y ∈ V lies in at least n(T/λ) of the sets C_s, s ∈ S ∪ {x̂} -/
theorem count_pointwise (h : Hyp d a b f M K) {T η α ε r0 : ℝ} (hT : 1 ≤ T) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hr0 : ∀ xs ∈ Xstar a b f, ∀ x, d1 x xs < r0 → x ∈ Icc a b) (hα : 0 < α)
    (hαr : α ≤ r0) (hKα : K * α ≤ η / (d * T) * M) (hε : 0 < ε)
    (hε1 : ε ≤ α * M / (32 * d * T)) {S : Finset (Fin d → ℝ)} {xh : Fin d → ℝ}
    (hSD : ∀ s ∈ S, s ∈ Icc a b) (hxh : xh ∈ Icc a b) (hG : PropG a b f M ε S xh)
    {y : Fin d → ℝ} (hy : y ∈ Vset a b f α) :
    ncov d (T / lam η) ≤ ((insert xh S).filter (fun s => y ∈ Cset a b f M ε α T η s)).card := by
  classical
  obtain ⟨hyD, xs, hxs, hyxs⟩ := hy
  have hM := h.hM
  have hK := h.hK
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.hd
  have hdT : 1 ≤ (d : ℝ) * T := by nlinarith
  set m := sInf (f '' Icc a b) with hm_def
  have hm : m = f xs := h.m_eq hxs
  set lm := lam η
  have hlm1 : 1 ≤ lm := lam_ge_one hη0.le (by linarith)
  have hlmη : lm * (1 - η) = 1 + η := lam_mul (by linarith)
  set ρ := Rf a b f M ε y
  have hρ : 0 < ρ := h.Rf_pos hε hyD
  have hρM : M * ρ = f y - m + ε := by simp only [ρ, Rf, hm_def]; field_simp
  -- q = η/(dT)
  set q := η / (d * T)
  have hq : q ≤ η := div_le_self hη0.le hdT
  have hq0 : 0 ≤ q := by positivity
  have hqdT : q * (d * T) = η := by simp only [q]; field_simp
  have hKα' : (d * T) * (K * α) ≤ η * M := by
    have := mul_le_mul_of_nonneg_left hKα (by linarith : (0 : ℝ) ≤ d * T)
    calc (d * T) * (K * α) ≤ (d * T) * (η / (d * T) * M) := this
      _ = η * M := by field_simp
  -- smallness: d T ρ ≤ α/16
  have hsmall : d * T * ρ ≤ α / 16 := by
    have hquad := h.quad hxs hyD
    have h1 : d1 y xs ^ 2 ≤ (α / 16) ^ 2 := pow_le_pow_left₀ (d1_nonneg _ _) hyxs.le 2
    have h2 : f y - m ≤ K / 2 * (α / 16) ^ 2 := by
      rw [hm]; exact hquad.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : (d * T) * ε ≤ α * M / 32 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hε1 (by linarith : (0 : ℝ) ≤ 32 * d * T)
      calc d * T * ε * 32 = 32 * d * T * ε := by ring
        _ ≤ 32 * d * T * (α * M / (32 * d * T)) := this
        _ = α * M := by field_simp
    have h4 : (d * T) * (f y - m) ≤ η * M * α / 512 := by
      calc (d * T) * (f y - m) ≤ (d * T) * (K / 2 * (α / 16) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = ((d * T) * (K * α)) * α / 512 := by ring
        _ ≤ (η * M) * α / 512 := by gcongr
    have h5 : M * (d * T * ρ) ≤ M * (α / 16) := by
      rw [show M * (d * T * ρ) = (d * T) * (M * ρ) by ring, hρM,
        show (d : ℝ) * T * (f y - m + ε) = d * T * (f y - m) + d * T * ε by ring]
      have hMα := mul_pos hM hα
      have h6 : η * (M * α) ≤ 1 / 4 * (M * α) := mul_le_mul_of_nonneg_right hη hMα.le
      have e1 : η * M * α = η * (M * α) := by ring
      have e2 : α * M = M * α := by ring
      rw [e1] at h4; rw [e2] at h3
      linarith
    exact le_of_mul_le_mul_left h5 hM
  -- the cover of [0, T/λ]^d
  set L := lm * ρ
  have hL : 0 < L := by positivity
  set ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun s => L⁻¹ • (s - y)
  set Py := (insert xh S).filter (fun s => y ∈ Cset a b f M ε α T η s)
  have hcover : IsCover d (T / lm) (Py.image ψ) := by
    intro z hz
    set x := y + L • z
    have hxk : ∀ k, y k ≤ x k ∧ x k ≤ y k + T * ρ := by
      intro k
      have hz0 := (hz k).1; have hz1 := (hz k).2
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith
      · have : L * z k ≤ L * (T / lm) := mul_le_mul_of_nonneg_left hz1 hL.le
        have e : L * (T / lm) = T * ρ := by simp only [L]; field_simp
        linarith
    have hxy : d1 x y ≤ d * T * ρ := by
      unfold d1
      calc ∑ k, |x k - y k| ≤ ∑ _k : Fin d, T * ρ := Finset.sum_le_sum fun k _ => by
            rw [abs_of_nonneg (by linarith [(hxk k).1])]; linarith [(hxk k).2]
        _ = d * T * ρ := by simp; ring
    have hxxs : d1 x xs ≤ α / 8 := by
      have := d1_triangle x y xs; linarith
    have hxD : x ∈ Icc a b := hr0 xs hxs x (by linarith)
    obtain ⟨s, hsP, hsx⟩ := step1 h hε hxh hG x hxD
    have hsD : s ∈ Icc a b := by
      rcases Finset.mem_insert.1 hsP with rfl | hsS
      · exact hxh
      · exact hSD s hsS
    rw [d1_comm] at hsx
    have hεα : ε ≤ M * α / 8 := by
      have : α * M / (32 * d * T) ≤ M * α / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_pos hM hα]
      linarith
    obtain ⟨-, hfsx⟩ := step2 h hxs hα (by linarith : q ≤ 1 / 2) (by simpa [q] using hKα) hεα
      hxD hxxs hsD hsx
    have hfxy : |f x - f y| ≤ K * (α / 8) * d1 x y :=
      h.slope hxs hxD hyD hxxs (by linarith)
    set Rs := Rf a b f M ε s
    set Rx := Rf a b f M ε x
    have hRsM : M * Rs = f s - m + ε := by simp only [Rs, Rf, hm_def]; field_simp
    have hRxM : M * Rx = f x - m + ε := by simp only [Rx, Rf, hm_def]; field_simp
    have hRs : 0 < Rs := h.Rf_pos hε hsD
    have hdsx : d1 s x ≤ Rs := by
      have : M * d1 s x ≤ M * Rs := by rw [hRsM]; exact hsx
      exact le_of_mul_le_mul_left this hM
    -- |Rs - Rx| ≤ q Rs and |Rx - ρ| ≤ η ρ
    have hA : M * |Rs - Rx| ≤ M * (q * Rs) := by
      rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, mul_sub, hRsM, hRxM]
      calc |f s - m + ε - (f x - m + ε)| = |f s - f x| := by ring_nf
        _ ≤ q * M * d1 s x := hfsx
        _ ≤ q * M * Rs := mul_le_mul_of_nonneg_left hdsx (by positivity)
        _ = M * (q * Rs) := by ring
    have hA' := abs_le.1 (le_of_mul_le_mul_left hA hM)
    have hB : M * |Rx - ρ| ≤ M * (η * ρ) := by
      rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, mul_sub, hRxM, hρM]
      calc |f x - m + ε - (f y - m + ε)| = |f x - f y| := by ring_nf
        _ ≤ K * (α / 8) * d1 x y := hfxy
        _ ≤ K * α * (d * T * ρ) := by
            have : K * (α / 8) ≤ K * α := by nlinarith
            exact mul_le_mul this hxy (d1_nonneg _ _) (by positivity)
        _ = (d * T) * (K * α) * ρ := by ring
        _ ≤ η * M * ρ := by gcongr
        _ = M * (η * ρ) := by ring
    have hB' := abs_le.1 (le_of_mul_le_mul_left hB hM)
    have hqR : q * Rs ≤ η * Rs := mul_le_mul_of_nonneg_right hq hRs.le
    have hRs_le : Rs ≤ lm * ρ := by
      have h1 : Rs - η * Rs ≤ ρ + η * ρ := by linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have h2 : (1 - η) * Rs ≤ (1 - η) * (lm * ρ) := by
        calc (1 - η) * Rs = Rs - η * Rs := by ring
          _ ≤ ρ + η * ρ := h1
          _ = (1 - η) * (lm * ρ) := by rw [show (1 - η) * (lm * ρ) = (lm * (1 - η)) * ρ by ring, hlmη]; ring
      exact le_of_mul_le_mul_left h2 (by linarith)
    have hρ_le : ρ ≤ lm * Rs := by
      have h1 : ρ - η * ρ ≤ Rs + η * Rs := by linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have h2 : (1 - η) * ρ ≤ (1 - η) * (lm * Rs) := by
        calc (1 - η) * ρ = ρ - η * ρ := by ring
          _ ≤ Rs + η * Rs := h1
          _ = (1 - η) * (lm * Rs) := by rw [show (1 - η) * (lm * Rs) = (lm * (1 - η)) * Rs by ring, hlmη]; ring
      exact le_of_mul_le_mul_left h2 (by linarith)
    have hyC : y ∈ Cset a b f M ε α T η s := by
      refine ⟨⟨⟨hyD, xs, hxs, hyxs⟩, hyD, ?_⟩, ?_⟩
      · show Rs / lm ≤ ρ
        rw [div_le_iff₀ (by linarith)]; linarith
      · intro k
        have hsk : |s k - x k| ≤ d1 s x :=
          Finset.single_le_sum (f := fun k => |s k - x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have hsk' := abs_le.1 hsk
        have hxk1 := (hxk k).1; have hxk2 := (hxk k).2
        constructor
        · show s k - (T + lm) * lm * Rs ≤ y k
          have h1 : (T + lm) * ρ ≤ (T + lm) * (lm * Rs) := mul_le_mul_of_nonneg_left hρ_le (by linarith)
          have h2 : (T + lm) * ρ = T * ρ + lm * ρ := by ring
          have h3 : (T + lm) * (lm * Rs) = (T + lm) * lm * Rs := by ring
          linarith
        · show y k ≤ s k + lm ^ 2 * Rs
          have h1 : 1 ≤ lm ^ 2 := one_le_pow₀ hlm1
          have : 1 * Rs ≤ lm ^ 2 * Rs := mul_le_mul_of_nonneg_right h1 hRs.le
          linarith
    refine ⟨ψ s, Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hsP, hyC⟩, rfl⟩, ?_⟩
    have e : d1 z (ψ s) = L⁻¹ * d1 x s := by
      unfold d1; rw [Finset.mul_sum]; congr 1; ext k
      simp only [ψ, x, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      rw [← abs_of_pos (inv_pos.2 hL), ← abs_mul, abs_of_pos (inv_pos.2 hL)]
      congr 1; field_simp; ring
    rw [e, d1_comm, inv_mul_le_iff₀ hL, mul_one]
    linarith
  calc ncov d (T / lm) ≤ (Py.image ψ).card := ncov_le hcover
    _ ≤ Py.card := Finset.card_image_le

/-! ### Step 4: integration -/

theorem Hyp.contOn_g (h : Hyp d a b f M K) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun y => (Rf a b f M ε y ^ d)⁻¹) (Icc a b) := by
  have hR : ContinuousOn (fun y => Rf a b f M ε y) (Icc a b) := by
    unfold Rf; exact ((h.contOn.sub continuousOn_const).add continuousOn_const).div_const _
  exact (hR.pow d).inv₀ fun y hy => (pow_pos (h.Rf_pos hε hy) d).ne'

theorem Hyp.integrableOn_g (h : Hyp d a b f M K) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (Rf a b f M ε y ^ d)⁻¹) (Icc a b) :=
  (h.contOn_g hε).integrableOn_compact isCompact_Icc

theorem isOpen_W (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (α : ℝ) :
    IsOpen {y : Fin d → ℝ | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16} := by
  have : {y : Fin d → ℝ | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16} =
      ⋃ xs ∈ Xstar a b f, {y | d1 y xs < α / 16} := by ext y; simp
  rw [this]
  exact isOpen_biUnion fun xs _ => isOpen_lt (continuous_d1 xs) continuous_const

theorem measurableSet_Vset (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (α : ℝ) :
    MeasurableSet (Vset a b f α) :=
  measurableSet_Icc.inter (isOpen_W a b f α).measurableSet

theorem box_eq (lo hi : Fin d → ℝ) : {y : Fin d → ℝ | ∀ k, lo k ≤ y k ∧ y k ≤ hi k} = Icc lo hi := by
  ext y; simp [Pi.le_def, forall_and]

theorem Hyp.measurableSet_Cset (h : Hyp d a b f M K) {ε : ℝ} (_hε : 0 < ε) (α T η : ℝ)
    (s : Fin d → ℝ) : MeasurableSet (Cset a b f M ε α T η s) := by
  have hR : ContinuousOn (fun y => Rf a b f M ε y) (Icc a b) := by
    unfold Rf; exact ((h.contOn.sub continuousOn_const).add continuousOn_const).div_const _
  refine ((measurableSet_Vset a b f α).inter ?_).inter ?_
  · exact (hR.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
  · have := box_eq (fun k => s k - (T + lam η) * lam η * Rf a b f M ε s)
      (fun k => s k + lam η ^ 2 * Rf a b f M ε s)
    rw [this]; exact measurableSet_Icc

theorem Cset_subset_V (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε α T η : ℝ) (s : Fin d → ℝ) :
    Cset a b f M ε α T η s ⊆ Vset a b f α := fun _ hy => hy.1.1

/-- ∫_{C_s} R^{-d} ≤ ((T+2λ)λ²)^d -/
theorem Hyp.int_Cset_le (h : Hyp d a b f M K) {ε : ℝ} (hε : 0 < ε) {α T η : ℝ} (hT : 0 ≤ T)
    (hη0 : 0 ≤ η) (hη1 : η < 1) {s : Fin d → ℝ} (hs : s ∈ Icc a b) :
    ∫ y in Cset a b f M ε α T η s, (Rf a b f M ε y ^ d)⁻¹ ≤ ((T + 2 * lam η) * lam η ^ 2) ^ d := by
  set lm := lam η
  have hlm1 : 1 ≤ lm := lam_ge_one hη0 hη1
  set Rs := Rf a b f M ε s
  have hRs : 0 < Rs := h.Rf_pos hε hs
  set C := Cset a b f M ε α T η s
  have hC : MeasurableSet C := h.measurableSet_Cset hε α T η s
  set c := ((Rs / lm) ^ d)⁻¹
  have hCD : C ⊆ Icc a b := fun y hy => hy.1.2.1
  have hbound : ∀ y ∈ C, (Rf a b f M ε y ^ d)⁻¹ ≤ c := by
    intro y hy
    have h1 : Rs / lm ≤ Rf a b f M ε y := hy.1.2.2
    have h2 : 0 < Rs / lm := by positivity
    exact inv_anti₀ (pow_pos h2 d) (pow_le_pow_left₀ h2.le h1 d)
  set lo : Fin d → ℝ := fun k => s k - (T + lm) * lm * Rs
  set hi : Fin d → ℝ := fun k => s k + lm ^ 2 * Rs
  have hCB : C ⊆ Icc lo hi := by
    intro y hy; rw [← box_eq]; exact hy.2
  have hvol : volume (Icc lo hi) = ENNReal.ofReal (((T + 2 * lm) * lm * Rs) ^ d) := by
    rw [Real.volume_Icc_pi]
    have : ∀ k, hi k - lo k = (T + 2 * lm) * lm * Rs := fun k => by simp only [hi, lo]; ring
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hfin : volume C ≤ ENNReal.ofReal (((T + 2 * lm) * lm * Rs) ^ d) :=
    hvol ▸ measure_mono hCB
  have hCfin : volume C < ⊤ := lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  calc ∫ y in C, (Rf a b f M ε y ^ d)⁻¹ ≤ ∫ _y in C, c :=
        setIntegral_mono_on ((h.integrableOn_g hε).mono_set hCD)
          (integrableOn_const hCfin.ne) hC hbound
    _ = (volume C).toReal * c := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ (((T + 2 * lm) * lm * Rs) ^ d) * c := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((T + 2 * lm) * lm * Rs) ^ d)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    _ = ((T + 2 * lm) * lm ^ 2) ^ d := by
        simp only [c]; rw [div_pow, inv_div, mul_div_assoc', ← mul_pow, div_eq_iff (by positivity),
          ← mul_pow]
        congr 1; ring

open Classical in
/-- Step 4: n(T/λ) ∫_V R^{-d} ≤ (|S|+1)((T+2λ)λ²)^d -/
theorem main_ineq (h : Hyp d a b f M K) {T η α ε r0 : ℝ} (hT : 1 ≤ T) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hr0 : ∀ xs ∈ Xstar a b f, ∀ x, d1 x xs < r0 → x ∈ Icc a b) (hα : 0 < α)
    (hαr : α ≤ r0) (hKα : K * α ≤ η / (d * T) * M) (hε : 0 < ε)
    (hε1 : ε ≤ α * M / (32 * d * T)) {S : Finset (Fin d → ℝ)} {xh : Fin d → ℝ}
    (hSD : ∀ s ∈ S, s ∈ Icc a b) (hxh : xh ∈ Icc a b) (hG : PropG a b f M ε S xh) :
    (ncov d (T / lam η) : ℝ) * ∫ y in Vset a b f α, (Rf a b f M ε y ^ d)⁻¹ ≤
      ((S.card : ℝ) + 1) * ((T + 2 * lam η) * lam η ^ 2) ^ d := by
  set g := fun y => (Rf a b f M ε y ^ d)⁻¹
  set V := Vset a b f α
  set P := insert xh S
  have hV : MeasurableSet V := measurableSet_Vset a b f α
  have hVD : V ⊆ Icc a b := fun y hy => hy.1
  have hgV : IntegrableOn g V := (h.integrableOn_g hε).mono_set hVD
  have hPD : ∀ s ∈ P, s ∈ Icc a b := by
    intro s hs; rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hxh
    · exact hSD s hs
  have hg0 : ∀ y ∈ V, 0 ≤ g y := fun y hy => (inv_pos.2 (pow_pos (h.Rf_pos hε (hVD hy)) d)).le
  have hpt : ∀ y ∈ V, (ncov d (T / lam η) : ℝ) * g y ≤
      ∑ s ∈ P, (Cset a b f M ε α T η s).indicator g y := by
    intro y hy
    have hc := count_pointwise h hT hη0 hη hr0 hα hαr hKα hε hε1 hSD hxh hG hy
    have e : ∑ s ∈ P, (Cset a b f M ε α T η s).indicator g y =
        ((P.filter (fun s => y ∈ Cset a b f M ε α T η s)).card : ℝ) * g y := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Set.indicator_apply, Nat.cast_one, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg0 y hy)
  have hind : ∀ s ∈ P, IntegrableOn ((Cset a b f M ε α T η s).indicator g) V := fun s _ =>
    hgV.indicator (h.measurableSet_Cset hε α T η s)
  calc (ncov d (T / lam η) : ℝ) * ∫ y in V, g y = ∫ y in V, (ncov d (T / lam η) : ℝ) * g y := by
        rw [integral_const_mul]
    _ ≤ ∫ y in V, ∑ s ∈ P, (Cset a b f M ε α T η s).indicator g y :=
        setIntegral_mono_on (hgV.const_mul _) (integrable_finsetSum P hind) hV hpt
    _ = ∑ s ∈ P, ∫ y in V, (Cset a b f M ε α T η s).indicator g y := integral_finsetSum P hind
    _ = ∑ s ∈ P, ∫ y in Cset a b f M ε α T η s, g y := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [setIntegral_indicator (h.measurableSet_Cset hε α T η s),
          Set.inter_eq_right.2 (Cset_subset_V a b f M ε α T η s)]
    _ ≤ ∑ _s ∈ P, ((T + 2 * lam η) * lam η ^ 2) ^ d :=
        Finset.sum_le_sum fun s hs => h.int_Cset_le hε (by linarith) hη0.le (by linarith) (hPD s hs)
    _ = (P.card : ℝ) * ((T + 2 * lam η) * lam η ^ 2) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((S.card : ℝ) + 1) * ((T + 2 * lam η) * lam η ^ 2) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by have := lam_ge_one hη0.le (by linarith : η < 1); positivity)
        exact_mod_cast Finset.card_insert_le xh S

/-! ### Step 5 -/

/-- J_ε = ∫_D R_ε^{-d} -/
noncomputable def Jint (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε : ℝ) : ℝ :=
  ∫ y in Icc a b, (Rf a b f M ε y ^ d)⁻¹

theorem Hyp.offV_bound (h : Hyp d a b f M K) {α : ℝ} (hα : 0 < α) :
    ∃ B, 0 ≤ B ∧ ∀ ε, 0 < ε →
      ∫ y in Icc a b \ {y | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16}, (Rf a b f M ε y ^ d)⁻¹ ≤ B := by
  set W := {y : Fin d → ℝ | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16}
  set F := Icc a b \ W
  have hFc : IsCompact F := isCompact_Icc.diff (isOpen_W a b f α)
  have hFD : F ⊆ Icc a b := sdiff_subset
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨0, le_rfl, fun ε _ => ?_⟩
    rw [hF, Measure.restrict_empty, integral_zero_measure]
  obtain ⟨x0, hx0F, hx0min⟩ := hFc.exists_isMinOn hF (h.contOn.mono hFD)
  set m := sInf (f '' Icc a b) with hm_def
  have hc : 0 < f x0 - m := by
    by_contra hle
    push Not at hle
    have hx0D : x0 ∈ Icc a b := hx0F.1
    have hxs : x0 ∈ Xstar a b f := ⟨hx0D, fun y hy => by have := h.m_le hy; linarith⟩
    exact hx0F.2 ⟨x0, hxs, by rw [d1_self]; positivity⟩
  have hM := h.hM
  set c := f x0 - m
  set g0 := ((c / M) ^ d)⁻¹
  refine ⟨g0 * (volume (Icc a b)).toReal, by positivity, fun ε hε => ?_⟩
  have hbound : ∀ y ∈ F, (Rf a b f M ε y ^ d)⁻¹ ≤ g0 := by
    intro y hy
    have h1 : c / M ≤ Rf a b f M ε y := by
      unfold Rf; rw [← hm_def]
      have : f x0 ≤ f y := hx0min hy
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    exact inv_anti₀ (pow_pos (by positivity) d) (pow_le_pow_left₀ (by positivity) h1 d)
  have hFm : MeasurableSet F := measurableSet_Icc.diff (isOpen_W a b f α).measurableSet
  have hvolF : volume F ≤ volume (Icc a b) := measure_mono hFD
  have hvolD : volume (Icc a b) < ⊤ := isCompact_Icc.measure_lt_top
  calc ∫ y in F, (Rf a b f M ε y ^ d)⁻¹ ≤ ∫ _y in F, g0 :=
        setIntegral_mono_on ((h.integrableOn_g hε).mono_set hFD)
          (integrableOn_const (lt_of_le_of_lt hvolF hvolD).ne) hFm hbound
    _ = (volume F).toReal * g0 := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ (volume (Icc a b)).toReal * g0 :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hvolD.ne hvolF) (by positivity)
    _ = g0 * (volume (Icc a b)).toReal := mul_comm _ _

/-- J_ε ≥ c ε^{-d/2} -/
theorem Hyp.J_lower (h : Hyp d a b f M K) :
    ∃ c > 0, ∃ ε1 > 0, ∀ ε, 0 < ε → ε ≤ ε1 → c ≤ Jint a b f M ε * (Real.sqrt ε) ^ d := by
  obtain ⟨x0, hx0D, hx0min⟩ := h.exists_min
  have hx0 : x0 ∈ Xstar a b f := ⟨hx0D, hx0min⟩
  obtain ⟨r0, hr0, hball⟩ := h.exists_ball
  have hM := h.hM
  have hK := h.hK
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.hd
  set c := (M / ((K / 2 + 1) * d)) ^ d
  refine ⟨c, by positivity, (r0 / 2) ^ 2, by positivity, fun ε hε hε1 => ?_⟩
  set s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.2 hε
  have hss : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hsr : s < r0 := by
    have : s ≤ r0 / 2 := by
      rw [show r0 / 2 = Real.sqrt ((r0 / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hε1
    linarith
  set hi : Fin d → ℝ := fun k => x0 k + s / d
  set Q := Icc x0 hi
  have hQd1 : ∀ y ∈ Q, d1 y x0 ≤ s := by
    intro y hy
    unfold d1
    calc ∑ k, |y k - x0 k| ≤ ∑ _k : Fin d, s / d := Finset.sum_le_sum fun k _ => by
          have h1 := hy.1 k; have h2 := hy.2 k
          simp only [hi] at h2
          rw [abs_of_nonneg (by linarith)]; linarith
      _ = s := by simp; field_simp
  have hQD : Q ⊆ Icc a b := fun y hy => hball x0 hx0 y (lt_of_le_of_lt (hQd1 y hy) hsr)
  set g0 := (((K / 2 + 1) * ε / M) ^ d)⁻¹
  have hbound : ∀ y ∈ Q, g0 ≤ (Rf a b f M ε y ^ d)⁻¹ := by
    intro y hy
    have hyD := hQD hy
    have hR := h.Rf_pos hε hyD
    have h1 : Rf a b f M ε y ≤ (K / 2 + 1) * ε / M := by
      unfold Rf; rw [h.m_eq hx0]
      have hq := h.quad hx0 hyD
      have h2 : d1 y x0 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (d1_nonneg _ _) (hQd1 y hy) 2
      have h3 : K / 2 * d1 y x0 ^ 2 ≤ K / 2 * ε := by
        rw [← hss]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    exact inv_anti₀ (pow_pos hR d) (pow_le_pow_left₀ hR.le h1 d)
  have hvolQ : volume Q = ENNReal.ofReal ((s / d) ^ d) := by
    rw [Real.volume_Icc_pi]
    have : ∀ k, hi k - x0 k = s / d := fun k => by simp only [hi]; ring
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hQint : g0 * (s / d) ^ d ≤ ∫ y in Q, (Rf a b f M ε y ^ d)⁻¹ := by
    calc g0 * (s / d) ^ d = ∫ _y in Q, g0 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvolQ, ENNReal.toReal_ofReal (by positivity)]
          ring
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by rw [hvolQ]; exact ENNReal.ofReal_ne_top))
          ((h.integrableOn_g hε).mono_set hQD) measurableSet_Icc hbound
  have hJQ : ∫ y in Q, (Rf a b f M ε y ^ d)⁻¹ ≤ Jint a b f M ε := by
    unfold Jint
    refine setIntegral_mono_set (h.integrableOn_g hε) ?_ (Eventually.of_forall hQD)
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy => ?_)
    exact (inv_pos.2 (pow_pos (h.Rf_pos hε hy) d)).le
  have key : c = g0 * (s / d) ^ d * s ^ d := by
    simp only [c, g0]
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    have : ε ≠ 0 := hε.ne'
    rw [← hss]; field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_right (hQint.trans hJQ) (by positivity)

end PartB2

theorem nu_nonneg (d : ℕ) : 0 ≤ nu d :=
  le_ciInf fun T => div_nonneg (by positivity) (pow_nonneg T.2.le _)

section PartBfinal

variable {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

theorem tendsto_lam : Tendsto (fun T : ℝ => lam (1 / T)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hc : ContinuousAt lam 0 := by
    unfold lam
    exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)
  have := hc.tendsto.comp h0
  rw [show lam 0 = 1 by simp [lam]] at this
  exact this

theorem theta_exists (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 4 ≤ T ∧ (1 - δ) * ((T + 2 * lam (1 / T)) * lam (1 / T) ^ 2) ^ d ≤ (T / lam (1 / T)) ^ d := by
  set r : ℝ → ℝ := fun T => (T / lam (1 / T)) / ((T + 2 * lam (1 / T)) * lam (1 / T) ^ 2)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h1 := tendsto_lam
    have h0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    have h2 : Tendsto (fun T : ℝ => 1 / (lam (1 / T) ^ 3 * (1 + 2 * (lam (1 / T) * (1 / T)))))
        atTop (𝓝 (1 / (1 ^ 3 * (1 + 2 * (1 * 0))))) := by
      refine tendsto_const_nhds.div ((h1.pow 3).mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (h1.mul h0)))) (by norm_num)
    simp only [one_pow, mul_zero, add_zero, mul_one, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with T hT
    have hT0 : 0 < T := by linarith
    have hη : 1 / T < 1 := by rw [div_lt_one hT0]; exact hT
    have hl : 0 < lam (1 / T) := lt_of_lt_of_le one_pos (lam_ge_one (by positivity) hη)
    simp only [r]
    field_simp
  have hrd : Tendsto (fun T => r T ^ d) atTop (𝓝 1) := by simpa using hr.pow d
  obtain ⟨T, hT⟩ := ((hrd.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).and
    (eventually_ge_atTop 4)).exists
  refine ⟨T, hT.2, ?_⟩
  have hT0 : 0 < T := by linarith [hT.2]
  have hη : 1 / T < 1 := by rw [div_lt_one hT0]; linarith [hT.2]
  have hl : 0 < lam (1 / T) := lt_of_lt_of_le one_pos (lam_ge_one (by positivity) hη)
  have hK : 0 < ((T + 2 * lam (1 / T)) * lam (1 / T) ^ 2) ^ d := by positivity
  have e : (T / lam (1 / T)) ^ d = r T ^ d * ((T + 2 * lam (1 / T)) * lam (1 / T) ^ 2) ^ d := by
    simp only [r]
    rw [← mul_pow, div_mul_cancel₀ _ (by positivity : ((T + 2 * lam (1 / T)) * lam (1 / T) ^ 2) ≠ 0)]
  rw [e]
  exact mul_le_mul_of_nonneg_right hT.1.le hK.le

theorem final_arith {ν θ Kc J B I N n δ : ℝ} (hν : 0 ≤ ν) (hKc : 0 < Kc) (hθ : (1 - δ / 2) * Kc ≤ θ)
    (hn : ν * θ ≤ n) (hmi : n * I ≤ N * Kc) (hI : J - B ≤ I) (hI0 : 0 ≤ I) (hB : 0 ≤ B)
    (hJ : 2 * B ≤ δ * J) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) : (1 - δ) * ν * J ≤ N := by
  have h1 : ν * ((1 - δ / 2) * Kc) ≤ ν * θ := mul_le_mul_of_nonneg_left hθ hν
  have h2 : ν * ((1 - δ / 2) * Kc) * I ≤ N * Kc :=
    (mul_le_mul_of_nonneg_right (h1.trans hn) hI0).trans hmi
  have h3 : ν * (1 - δ / 2) * I ≤ N := by
    have : (ν * (1 - δ / 2) * I) * Kc ≤ N * Kc := by
      calc (ν * (1 - δ / 2) * I) * Kc = ν * ((1 - δ / 2) * Kc) * I := by ring
        _ ≤ N * Kc := h2
    exact le_of_mul_le_mul_right this hKc
  have hνδ : 0 ≤ ν * (1 - δ / 2) := mul_nonneg hν (by linarith)
  have h4 : ν * (1 - δ / 2) * (J - B) ≤ ν * (1 - δ / 2) * I := mul_le_mul_of_nonneg_left hI hνδ
  have h5 : (1 - δ) * ν * J ≤ ν * (1 - δ / 2) * (J - B) := by
    have hδB : 0 ≤ δ * B := mul_nonneg hδ0 hB
    have hin : 0 ≤ (δ / 2) * J - (1 - δ / 2) * B := by
      have e : (δ / 2) * J - (1 - δ / 2) * B = (δ * J - 2 * B) / 2 + δ * B / 2 := by ring
      rw [e]; linarith
    have : 0 ≤ ν * ((δ / 2) * J - (1 - δ / 2) * B) := mul_nonneg hν hin
    have e2 : ν * (1 - δ / 2) * (J - B) - (1 - δ) * ν * J = ν * ((δ / 2) * J - (1 - δ / 2) * B) := by
      ring
    linarith
  linarith

/-- **Lower bound** (core form, with the standing hypotheses bundled in `Hyp`). -/
theorem lower_bound_core (h : Hyp d a b f M K) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → ∀ S : Finset (Fin d → ℝ), (∀ s ∈ S, s ∈ Icc a b) →
      ∀ xh ∈ Icc a b, PropG a b f M ε S xh → (1 - δ) * nu d * Jint a b f M ε ≤ S.card + 1 := by
  obtain ⟨T, hT4, hθ⟩ := theta_exists d (show 0 < δ / 2 by positivity)
  have hT0 : 0 < T := by linarith
  set η := 1 / T with hη_def
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := by rw [hη_def, div_le_div_iff₀ hT0 (by norm_num)]; linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.hd
  have hM := h.hM
  have hK := h.hK
  obtain ⟨r0, hr0, hball⟩ := h.exists_ball
  set q := η / (d * T)
  have hq : 0 < q := by positivity
  set α := min r0 (q * M / (K + 1))
  have hα : 0 < α := lt_min hr0 (by positivity)
  have hαr : α ≤ r0 := min_le_left _ _
  have hKα : K * α ≤ η / (d * T) * M := by
    have h1 : α ≤ q * M / (K + 1) := min_le_right _ _
    have h2 : K * α ≤ K * (q * M / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (q * M / (K + 1)) ≤ q * M := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [mul_pos hq hM]
    linarith
  obtain ⟨B, hB0, hB⟩ := h.offV_bound hα
  obtain ⟨c, hc, ε1, hε1, hJ⟩ := h.J_lower
  set ε2 := (c * δ / (2 * B + 2)) ^ 2
  have hε2 : 0 < ε2 := by positivity
  refine ⟨min (min (α * M / (32 * d * T)) ε1) (min 1 ε2), by positivity, ?_⟩
  intro ε hε hεlt S hSD xh hxh hG
  have hεa : ε ≤ α * M / (32 * d * T) := by
    have := hεlt.le; simp only [le_min_iff] at this ⊢; linarith [this.1.1]
  have hεb : ε ≤ ε1 := by have := hεlt.le; simp only [le_min_iff] at this; exact this.1.2
  have hεc : ε ≤ 1 := by have := hεlt.le; simp only [le_min_iff] at this; exact this.2.1
  have hεd : ε ≤ ε2 := by have := hεlt.le; simp only [le_min_iff] at this; exact this.2.2
  set lm := lam η
  have hlm1 : 1 ≤ lm := lam_ge_one hη0.le (by linarith)
  set Kc := ((T + 2 * lm) * lm ^ 2) ^ d
  have hKc : 0 < Kc := by positivity
  have hmi := main_ineq h (by linarith) hη0 hη4 hball hα hαr hKα hε hεa hSD hxh hG
  set I := ∫ y in Vset a b f α, (Rf a b f M ε y ^ d)⁻¹
  have hI0 : 0 ≤ I := by
    refine setIntegral_nonneg (measurableSet_Vset a b f α) fun y hy => ?_
    exact (inv_pos.2 (pow_pos (h.Rf_pos hε hy.1) d)).le
  -- J = I + off-V part
  have hsplit : I + ∫ y in Icc a b \ {y | ∃ xs ∈ Xstar a b f, d1 y xs < α / 16},
      (Rf a b f M ε y ^ d)⁻¹ = Jint a b f M ε :=
    integral_inter_add_sdiff (isOpen_W a b f α).measurableSet (h.integrableOn_g hε)
  have hI : Jint a b f M ε - B ≤ I := by linarith [hB ε hε]
  have hTl : 0 < T / lm := by positivity
  have hn : nu d * (T / lm) ^ d ≤ ncov d (T / lm) := by
    have := nu_le (d := d) hTl
    rwa [le_div_iff₀ (by positivity)] at this
  -- J ≥ 2B/δ
  have hJ2 : 2 * B ≤ δ * Jint a b f M ε := by
    have h1 := hJ ε hε hεb
    set s := Real.sqrt ε
    have hs0 : 0 < s := Real.sqrt_pos.2 hε
    have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hεc
    have hsd : s ^ d ≤ s := by
      calc s ^ d ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 h.hd
        _ = s := pow_one s
    have hs2 : s ≤ c * δ / (2 * B + 2) := by
      rw [show c * δ / (2 * B + 2) = Real.sqrt ε2 by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hεd
    have hJpos : 0 ≤ Jint a b f M ε := by
      unfold Jint
      refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
      exact (inv_pos.2 (pow_pos (h.Rf_pos hε hy) d)).le
    have h2 : c ≤ Jint a b f M ε * s := h1.trans (mul_le_mul_of_nonneg_left hsd hJpos)
    have h3 : Jint a b f M ε * s ≤ Jint a b f M ε * (c * δ / (2 * B + 2)) :=
      mul_le_mul_of_nonneg_left hs2 hJpos
    have h4 : c * (2 * B + 2) ≤ Jint a b f M ε * (c * δ) := by
      have := h2.trans h3
      rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
      linarith
    have h5 : (2 * B + 2) ≤ Jint a b f M ε * δ := by
      have : c * (2 * B + 2) ≤ c * (Jint a b f M ε * δ) := by linarith
      exact le_of_mul_le_mul_left this hc
    linarith
  exact final_arith (nu_nonneg d) hKc hθ hn hmi hI hI0 hB0 hJ2 hδ.le hδ1

end PartBfinal


/-! ### Lower bound, final statement -/

/-- **Lower bound** for every valid method.  Hypotheses written out exactly as in the setting:
D = Icc a b = Π_k [a_k, b_k]; `fderiv ℝ f x (Pi.single k 1)` is ∂_k f(x); `d1 x y = ∑ k, |x k - y k|`;
m = sInf (f '' D); the integrand is R_ε(y)^(-d) with R_ε = (f - m + ε)/M. -/
theorem lower_bound {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (f : (Fin d → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * d1 x y)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ k : Fin d,
      |fderiv ℝ f x (Pi.single k 1) - fderiv ℝ f y (Pi.single k 1)| ≤ K * d1 x y)
    (hint : ∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) :
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → ∀ S : Finset (Fin d → ℝ), (↑S ⊆ Icc a b) →
      ∀ xh ∈ Icc a b,
      (∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
        (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε) →
      (1 - δ) * nu d * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ≤ S.card + 1 := by
  have h : Hyp d a b f M K := ⟨hd, hab, hM, hK, hdiff, hlip, hgrad, hint⟩
  intro δ hδ
  obtain ⟨ε0, hε0, H⟩ := lower_bound_core h (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨ε0, hε0, fun ε hε hεlt S hS xh hxh hG => ?_⟩
  have h1 := H ε hε hεlt S (fun s hs => hS hs) xh hxh hG
  have hJ : 0 ≤ nu d * Jint a b f M ε := by
    refine mul_nonneg (nu_nonneg d) ?_
    unfold Jint
    exact setIntegral_nonneg measurableSet_Icc fun y hy => (inv_pos.2 (pow_pos (h.Rf_pos hε hy) d)).le
  have h2 : (1 - δ) * (nu d * Jint a b f M ε) ≤ (1 - min δ 1) * (nu d * Jint a b f M ε) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) hJ
  have e : ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ = Jint a b f M ε := rfl
  rw [e]
  calc (1 - δ) * nu d * Jint a b f M ε = (1 - δ) * (nu d * Jint a b f M ε) := by ring
    _ ≤ (1 - min δ 1) * (nu d * Jint a b f M ε) := h2
    _ = (1 - min δ 1) * nu d * Jint a b f M ε := by ring
    _ ≤ S.card + 1 := h1

end CoveringDensity

