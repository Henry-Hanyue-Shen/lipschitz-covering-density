import CoveringDensity.CountTotal
import CoveringDensity.CountParameters

/-! Count of evaluations of the method: `method_count_le : MethodCountBound` -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section UB
open scoped Classical

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

/-- the hypotheses are monotone in K -/
theorem Hyp.mono_K (h : Hyp nm a b f M K) : Hyp nm a b f M (max K 1) :=
  { hd := h.hd
    hab := h.hab
    hM := h.hM
    hK := le_trans h.hK (le_max_left _ _)
    diff := h.diff
    lip := h.lip
    grad := fun x hx y hy v => (h.grad x hx y hy v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (ndist_nonneg nm _ _)) (nm.nonneg' v))
    argmin := h.argmin }

/-- q(η) = (1+η)(1+3η/2)/(1−η) -/
noncomputable def qf (η : ℝ) : ℝ := (1 + η) * (1 + 3 * η / 2) / (1 - η)

theorem qf_zero : qf 0 = 1 := by unfold qf; norm_num

theorem tendsto_qf : Tendsto (fun L : ℝ => qf (1 / L)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hc : ContinuousAt qf 0 := by
    unfold qf
    exact ((continuousAt_const.add continuousAt_id).mul
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div_const _))).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  have := hc.tendsto.comp h0
  rw [qf_zero] at this
  exact this

theorem tendsto_ratio (hd : 1 ≤ d) :
    Tendsto (fun L : ℝ => (ncov nm L : ℝ) / L ^ d * qf (1 / L) ^ d) atTop (𝓝 (nu nm)) := by
  have := (tendsto_nu (nm := nm) hd).mul (tendsto_qf.pow d)
  rwa [one_pow, mul_one] at this

/-- final arithmetic of the count, in abstract form -/
theorem final_count_arith {d n0 : ℕ} (hd : d ≠ 0) {len J c δ ν Λ CD u v A n1 nT η θ : ℝ}
    (hδ : 0 < δ) (hν : 0 < ν) (hc : 0 < c) (hJ0 : 0 ≤ J) (hΛ : 4 ≤ Λ) (hCD : 5 / 2 ≤ CD)
    (hu : 0 < u) (hv : 0 < v) (hn1 : 0 ≤ n1) (hnT0 : 0 ≤ nT)
    (hA : A = CD * Λ ^ 2) (hη : η = 1 / Λ)
    (hnT : nT ≤ (Λ / 1 + 1) ^ d * n1)
    (hcJ : c ≤ J * (u ^ 2) ^ d)
    (h2n : (2 : ℝ) ^ n0 * (u / v) ≤ 2)
    (hθ : θ = δ / 3 * ν * c / (1 + n1))
    (eγ : u * Λ ^ 3 ≤ min 1 θ / (8 * v * CD))
    (eβ : 6 / (δ * ν) < Λ)
    (eα : nT / Λ ^ d * qf (1 / Λ) ^ d < (1 + δ / 3) * ν)
    (hcnt : len ≤ 2 ^ (d * n0) * (1 + (A + 1) ^ d * nT) + 2 * η * J +
        ((1 + η) * (1 + 3 * η / 2) / (1 - η) / Λ) ^ d * nT * J) :
    len ≤ (1 + δ) * ν * J := by
  have hΛ0 : 0 < Λ := by linarith
  have hCD0 : 0 < CD := by linarith
  -- third term
  have t3 : ((1 + η) * (1 + 3 * η / 2) / (1 - η) / Λ) ^ d * nT * J ≤ (1 + δ / 3) * ν * J := by
    have e : ((1 + η) * (1 + 3 * η / 2) / (1 - η) / Λ) ^ d * nT = nT / Λ ^ d * qf (1 / Λ) ^ d := by
      rw [hη, div_pow]; unfold qf; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right eα.le hJ0
  -- second term
  have t2 : 2 * η * J ≤ δ / 3 * ν * J := by
    refine mul_le_mul_of_nonneg_right ?_ hJ0
    rw [div_lt_iff₀ (by positivity)] at eβ
    rw [hη, show 2 * (1 / Λ) = 2 / Λ by ring, div_le_iff₀ hΛ0]
    nlinarith
  -- first term
  have hA1 : A + 1 ≤ 2 * CD * Λ ^ 2 := by
    rw [hA]; nlinarith [mul_pos hCD0 (pow_pos hΛ0 2)]
  have hA0 : 0 ≤ A + 1 := by rw [hA]; positivity
  have hP : 1 + (A + 1) ^ d * nT ≤ (1 + n1) * (4 * CD * Λ ^ 3) ^ d := by
    have h1 : (A + 1) ^ d ≤ (2 * CD * Λ ^ 2) ^ d := pow_le_pow_left₀ hA0 hA1 d
    have h2 : (Λ / 1 + 1) ^ d ≤ (2 * Λ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by rw [div_one]; linarith) d
    have h3 : nT ≤ (2 * Λ) ^ d * n1 := hnT.trans (mul_le_mul_of_nonneg_right h2 hn1)
    have h4 : (A + 1) ^ d * nT ≤ (2 * CD * Λ ^ 2) ^ d * ((2 * Λ) ^ d * n1) :=
      mul_le_mul h1 h3 hnT0 (by positivity)
    have e : (2 * CD * Λ ^ 2) ^ d * ((2 * Λ) ^ d * n1) = (4 * CD * Λ ^ 3) ^ d * n1 := by
      rw [← mul_assoc, ← mul_pow]; congr 2; ring
    have h5 : (1 : ℝ) ≤ (4 * CD * Λ ^ 3) ^ d := by
      refine one_le_pow₀ ?_
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hΛ 3, mul_pos hCD0 (pow_pos hΛ0 3)]
    nlinarith
  have hP0 : 0 ≤ 1 + (A + 1) ^ d * nT := by positivity
  have h2n' : (2 : ℝ) ^ n0 * u ^ 2 ≤ 2 * v * u := by
    have h := mul_le_mul_of_nonneg_right h2n (mul_pos hv hu).le
    have e : (2 : ℝ) ^ n0 * (u / v) * (v * u) = 2 ^ n0 * u ^ 2 := by field_simp
    rw [e] at h; linarith
  have hk : 0 < 8 * v * CD := by positivity
  rw [le_div_iff₀ hk] at eγ
  have hX0 : 0 ≤ u * Λ ^ 3 * (8 * v * CD) := by positivity
  have hX1 : u * Λ ^ 3 * (8 * v * CD) ≤ 1 := eγ.trans (min_le_left _ _)
  have hXθ : u * Λ ^ 3 * (8 * v * CD) ≤ θ := eγ.trans (min_le_right _ _)
  have hXd : (u * Λ ^ 3 * (8 * v * CD)) ^ d ≤ θ := (pow_le_of_le_one hX0 hX1 hd).trans hXθ
  have hn1' : 0 < 1 + n1 := by linarith
  have hθ' : (1 + n1) * θ = δ / 3 * ν * c := by rw [hθ]; field_simp
  have hmain : 2 ^ (d * n0) * (1 + (A + 1) ^ d * nT) * (u ^ 2) ^ d ≤ δ / 3 * ν * J * (u ^ 2) ^ d := by
    calc 2 ^ (d * n0) * (1 + (A + 1) ^ d * nT) * (u ^ 2) ^ d
        = (2 ^ n0 * u ^ 2) ^ d * (1 + (A + 1) ^ d * nT) := by rw [pow_mul', mul_pow]; ring
      _ ≤ (2 * v * u) ^ d * ((1 + n1) * (4 * CD * Λ ^ 3) ^ d) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h2n' d) hP hP0 (by positivity)
      _ = (1 + n1) * (u * Λ ^ 3 * (8 * v * CD)) ^ d := by
          rw [show u * Λ ^ 3 * (8 * v * CD) = 2 * v * u * (4 * CD * Λ ^ 3) by ring, mul_pow (2 * v * u) (4 * CD * Λ ^ 3)]; ring
      _ ≤ (1 + n1) * θ := mul_le_mul_of_nonneg_left hXd hn1'.le
      _ = δ / 3 * ν * c := hθ'
      _ ≤ δ / 3 * ν * (J * (u ^ 2) ^ d) := mul_le_mul_of_nonneg_left hcJ (by positivity)
      _ = δ / 3 * ν * J * (u ^ 2) ^ d := by ring
  have t1 : 2 ^ (d * n0) * (1 + (A + 1) ^ d * nT) ≤ δ / 3 * ν * J :=
    le_of_mul_le_mul_right hmain (by positivity)
  have : (1 + δ) * ν * J = δ / 3 * ν * J + δ / 3 * ν * J + (1 + δ / 3) * ν * J := by ring
  linarith

/-- **Count of evaluations.** For f as in the setting, the number of evaluated points of the
method is at most (1+δ) ν J_ε for small ε. -/
theorem method_count_le : MethodCountBound := by
  intro d nm a b f M K h0 δ hδ
  have h := h0.mono_K
  have hK : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  generalize max K 1 = K' at h hK
  obtain ⟨r0, τf, hgood⟩ := eventually_good h hK
  obtain ⟨c, hc, ε1, hε1, hJ⟩ := h.J_lower
  have hab := h.hab
  have hd := h.hd
  have hM := h.hM
  have hD := Del_pos (nm := nm) hab hd
  have hms := minSide_pos hab hd
  have hmsD := minSide_le_Del (nm := nm) hab hd
  have hC : 0 < M * Del nm a b := mul_pos hM hD
  have hν : 0 < nu nm := nu_pos nm
  have hCD : (5 : ℝ) / 2 ≤ 5 * Del nm a b / (2 * minSide a b) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hv : 0 < (M * Del nm a b) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hC _
  have hn1 : (0 : ℝ) ≤ (ncov nm 1 : ℝ) := Nat.cast_nonneg _
  have hθ0 : 0 < δ / 3 * nu nm * c / (1 + (ncov nm 1 : ℝ)) := by positivity
  have hk6 : 0 < min 1 (δ / 3 * nu nm * c / (1 + (ncov nm 1 : ℝ))) /
      (8 * (M * Del nm a b) ^ ((1 : ℝ) / 4) * (5 * Del nm a b / (2 * minSide a b))) := by
    have : 0 < min 1 (δ / 3 * nu nm * c / (1 + (ncov nm 1 : ℝ))) := lt_min one_pos hθ0
    positivity
  have Eγ := eventually_rpow_Lam_le hC (by norm_num : (0 : ℝ) < 1 / 4) 3 hk6
  have Eβ := (tendsto_Lam hC).eventually (eventually_gt_atTop (6 / (δ * nu nm)))
  have Eα := ((tendsto_ratio hd).comp (tendsto_Lam hC)).eventually
    (gt_mem_nhds (show nu nm < (1 + δ / 3) * nu nm by nlinarith))
  have Eε : Ioo (0 : ℝ) (min ε1 (M * Del nm a b)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hε1 hC)
  have E := hgood.and (Eα.and (Eβ.and (Eγ.and Eε)))
  obtain ⟨ε0, hε0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 E
  refine ⟨ε0, hε0, fun ε hε hlt => ?_⟩
  obtain ⟨⟨τ, G⟩, eα, eβ, eγ, hεI⟩ := hsub ⟨hε, hlt⟩
  have hε1' : ε ≤ ε1 := (hεI.2.trans_le (min_le_left _ _)).le
  have hεC : ε < M * Del nm a b := hεI.2.trans_le (min_le_right _ _)
  have hw : 0 < ε / (M * Del nm a b) := div_pos hε hC
  have hw1 : (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one hw.le ((div_lt_one hC).2 hεC) (by norm_num)
  have h2n := two_pow_pn0 hw hw1
  rw [Real.div_rpow hε.le hC.le] at h2n
  have hcJ := hJ ε hε hε1'
  rw [sqrt_eq_quarter_sq hε.le] at hcJ
  have hu : 0 < ε ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hε _
  have hcnt : ((pts nm a b M ε f).length : ℝ) ≤
      2 ^ (d * pn0 nm a b M ε) * (1 + (pA nm a b M ε + 1) ^ d * (pCT nm a b M ε).card) +
        2 * pEta nm a b M ε * Jint a b f M ε +
        ((1 + pEta nm a b M ε) * (1 + 3 * pEta nm a b M ε / 2) / (1 - pEta nm a b M ε) / pT nm a b M ε) ^ d *
          (pCT nm a b M ε).card * Jint a b f M ε :=
    G.count (pCT_spec (a := a) (b := b) (M := M) (ε := ε)).1 (pnstar nm a b M ε)
  have hJ0 := G.J_nonneg
  have hcard := (pCT_spec (nm := nm) (a := a) (b := b) (M := M) (ε := ε)).2
  have hT : pT nm a b M ε = Lam (M * Del nm a b) ε := rfl
  have hL4 : 4 ≤ Lam (M * Del nm a b) ε := Lam_ge _ _
  have hnT : (ncov nm (Lam (M * Del nm a b) ε) : ℝ) ≤
      (Lam (M * Del nm a b) ε / 1 + 1) ^ d * (ncov nm 1 : ℝ) :=
    ncov_tile_real one_pos (by linarith)
  rw [hcard, hT] at hcnt
  exact final_count_arith (d := d) (n0 := pn0 nm a b M ε) (by omega) hδ hν hc hJ0 hL4 hCD hu hv hn1
    (Nat.cast_nonneg _) (pA_eq hab hd) rfl hnT hcJ h2n rfl eγ eβ eα hcnt

end UB

end CoveringDensity

