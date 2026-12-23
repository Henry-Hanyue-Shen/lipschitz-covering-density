import CoveringDensity.Base

/-! # Values of the covering constant ν

`nu_supNorm`: ν = 2^(−d) for the sup norm in every dimension.  `nu_dim_one`: ν = 1/2 for every norm
when d = 1.  `nu_one`, `nu_two`: ν = 1/2 for the ℓ¹ norm with d = 1, 2.  `nu_ge_l1`: ν ≥ d!/2^d for
the ℓ¹ norm (volume bound). -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

/-- ν = 2^(−d) for the sup norm: the unit ball is a cube of side 2, which tiles. -/
theorem nu_supNorm (d : ℕ) : nu (supNorm d) = 1 / 2 ^ d := by
  apply le_antisymm
  · have h : ncov (supNorm d) 2 ≤ 1 := by
      have : IsCover (supNorm d) 2 {fun _ => 1} := by
        intro x hx
        refine ⟨_, Finset.mem_singleton_self _, ?_⟩
        show (supNorm d).N (x - fun _ => 1) ≤ 1
        refine (supNorm_le_iff _ zero_le_one).2 fun k => ?_
        have := hx k
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith
      simpa using ncov_le this
    have h' : (ncov (supNorm d) 2 : ℝ) ≤ 1 := by exact_mod_cast h
    refine (nu_le (by norm_num : (0 : ℝ) < 2)).trans ?_
    exact div_le_div_of_nonneg_right h' (by positivity)
  · exact nu_ge _

/-- for d = 1 every norm of the class has ν = 1/2 -/
theorem nu_dim_one (nm : BoxNorm 1) : nu nm = 1 / 2 := by
  apply le_antisymm
  · have h : ncov nm 2 ≤ 1 := by
      have : IsCover nm 2 {fun _ => 1} := by
        intro x hx
        refine ⟨_, Finset.mem_singleton_self _, ?_⟩
        refine (ndist_le_sum nm x _).trans ?_
        have := hx 0
        simp only [Fin.sum_univ_one]
        rw [abs_le]; constructor <;> linarith
      simpa using ncov_le this
    have h' : (ncov nm 2 : ℝ) ≤ 1 := by exact_mod_cast h
    refine (nu_le (by norm_num : (0 : ℝ) < 2)).trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have := nu_ge nm; simpa using this

/-- ν = 1/2 for the ℓ¹ norm with d = 1 -/
theorem nu_one : nu (l1Norm 1) = 1 / 2 := nu_dim_one _

/-! ### The ℓ¹ norm: volume bound and d = 2 -/

theorem volume_l1_ball {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) :
    volume {x : Fin d → ℝ | ndist (l1Norm _) x c ≤ 1} = ENNReal.ofReal (2 ^ d / (d.factorial : ℝ)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hset : {x : Fin d → ℝ | ndist (l1Norm _) x c ≤ 1} =
      (fun x => x + (-c)) ⁻¹' {x : Fin d → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
    ext x; simp [ndist, sub_eq_add_neg]
  rw [hset, measure_preimage_add_right, volume_sum_rpow_le (Fin d) le_rfl 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin, div_one]
  congr 1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
    show ((d : ℝ) + 1) = ((d : ℕ) : ℝ) + 1 from rfl, Real.Gamma_nat_eq_factorial]

/-- T^d ≤ n(T) · 2^d/d! -/
theorem ncov_volume_l1 {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 ≤ T) :
    T ^ d ≤ ncov (l1Norm d) T * (2 ^ d / (d.factorial : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := ncov_spec (l1Norm d) T
  have hsub : cube d T ⊆ ⋃ c ∈ C, {x | ndist (l1Norm _) x c ≤ 1} := by
    intro x hx; obtain ⟨c, hcC, h⟩ := hC x hx; exact mem_biUnion hcC h
  have h1 := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le C _)
  rw [volume_cube d hT] at h1
  simp only [volume_l1_ball hd, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hc] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

theorem ratio_ge_l1 {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) :
    (d.factorial : ℝ) / 2 ^ d ≤ (ncov (l1Norm d) T : ℝ) / T ^ d := by
  have h := ncov_volume_l1 hd hT.le
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [div_le_div_iff₀ h2 (by positivity)]
  rw [mul_div_assoc'] at h
  rw [le_div_iff₀ hf] at h
  linarith

theorem nu_ge_l1 {d : ℕ} (hd : 1 ≤ d) : (d.factorial : ℝ) / 2 ^ d ≤ nu (l1Norm d) :=
  le_ciInf fun T => ratio_ge_l1 hd T.2

/-- the checkerboard cover of [0,2k]^2 by 2(k+1)^2 diamonds -/
theorem ncov_two_le (k : ℕ) : ncov (l1Norm 2) (2 * k) ≤ 2 * (k + 1) ^ 2 := by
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
  have hfin : ndist (l1Norm _) x ![(i : ℝ), (j : ℝ)] ≤ 1 := by
    simp only [ndist, l1Norm_apply, Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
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

theorem nu_two : nu (l1Norm 2) = 1 / 2 := by
  apply le_antisymm
  · -- ν ≤ 2(k+1)^2/(2k)^2 → 1/2
    have hle : ∀ k : ℕ, 1 ≤ k → nu (l1Norm 2) ≤ (1 / 2) * (1 + 1 / (k : ℝ)) ^ 2 := by
      intro k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      refine (nu_le (by positivity : (0 : ℝ) < 2 * k)).trans ?_
      have h : (ncov (l1Norm 2) (2 * k) : ℝ) ≤ 2 * (k + 1) ^ 2 := by exact_mod_cast ncov_two_le k
      rw [div_le_iff₀ (by positivity)]
      calc (ncov (l1Norm 2) (2 * k) : ℝ) ≤ 2 * (k + 1) ^ 2 := h
        _ = (1 / 2) * (1 + 1 / (k : ℝ)) ^ 2 * (2 * k) ^ 2 := by field_simp
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (1 + 1 / (k : ℝ)) ^ 2) atTop (𝓝 ((1 / 2) * (1 + 0) ^ 2)) :=
      ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul _
    simp only [add_zero, one_pow, mul_one] at hlim
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩)
  · have := nu_ge_l1 (d := 2) (by norm_num); norm_num [Nat.factorial] at this ⊢; linarith

end CoveringDensity
