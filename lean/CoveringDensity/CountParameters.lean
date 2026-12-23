import CoveringDensity.CountCells

/-! Count of evaluations, block P: the parameters Λ, T, η, A, n0, C_T satisfy `Good` for small ε. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section P
open scoped Classical

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε : ℝ}

theorem Del_pos (hab : ∀ k, a k < b k) (hd : 1 ≤ d) : 0 < Del nm a b :=
  lt_of_lt_of_le (abs_pos.2 (sub_pos.2 (hab ⟨0, hd⟩)).ne') (nm.abs_le' (b - a) ⟨0, hd⟩)

theorem minSide_le (k : Fin d) : minSide a b ≤ b k - a k :=
  ciInf_le (Finite.bddBelow_range _) k

theorem minSide_pos (hab : ∀ k, a k < b k) (hd : 1 ≤ d) : 0 < minSide a b := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun k => b k - a k)
  unfold minSide; rw [← hi]; exact sub_pos.2 (hab i)

theorem minSide_le_Del (_hab : ∀ k, a k < b k) (hd : 1 ≤ d) : minSide a b ≤ Del nm a b :=
  (minSide_le ⟨0, hd⟩).trans ((le_abs_self _).trans (nm.abs_le' (b - a) ⟨0, hd⟩))

theorem pLam_ge : 4 ≤ pLam nm a b M ε := Lam_ge _ _

theorem pA_eq (hab : ∀ k, a k < b k) (hd : 1 ≤ d) :
    pA nm a b M ε = 5 * Del nm a b / (2 * minSide a b) * pLam nm a b M ε ^ 2 := by
  have h4 := pLam_ge (nm := nm) (a := a) (b := b) (M := M) (ε := ε)
  have hms := minSide_pos hab hd
  have hL : 0 < pLam nm a b M ε := by linarith
  unfold pA pT pEta; field_simp

theorem p_hside (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (n : ℕ) (i : Fin d) :
    5 * pT nm a b M ε * hl nm a b n ≤ pA nm a b M ε * pEta nm a b M ε * cside a b n i := by
  have h4 := pLam_ge (nm := nm) (a := a) (b := b) (M := M) (ε := ε)
  have hms := minSide_pos hab hd
  have hD := Del_pos (nm := nm) hab hd
  have hL : 0 < pLam nm a b M ε := by linarith
  have e : pA nm a b M ε * pEta nm a b M ε = 5 * Del nm a b * pLam nm a b M ε / (2 * minSide a b) := by
    unfold pA pT pEta; field_simp
  rw [e]
  have hi := minSide_le (a := a) (b := b) i
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc 5 * pT nm a b M ε * hl nm a b n
      = 5 * Del nm a b * pLam nm a b M ε / (2 * minSide a b) * (minSide a b / 2 ^ n) := by
        unfold pT hl; field_simp
    _ ≤ 5 * Del nm a b * pLam nm a b M ε / (2 * minSide a b) * cside a b n i := by
        unfold cside
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi h2.le) (by positivity)

theorem pCT_spec : IsCover nm (pT nm a b M ε) (pCT nm a b M ε) ∧
    (pCT nm a b M ε).card = ncov nm (pT nm a b M ε) := by
  unfold pCT; rw [dif_pos (ncov_spec nm _)]; exact (ncov_spec nm _).choose_spec

theorem rpow_quarter_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem sqrt_eq_quarter_sq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x = (x ^ ((1 : ℝ) / 4)) ^ 2 := by
  have e : x = ((x ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by
    rw [← pow_mul]; exact (rpow_quarter_pow hx).symm
  conv_lhs => rw [e]
  exact Real.sqrt_sq (by positivity)

theorem pn0_spec (hw : 0 < ε / (M * Del nm a b)) :
    ((2 : ℝ) ^ (pn0 nm a b M ε))⁻¹ ≤ (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) := by
  have hpos : 0 < (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hw _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine Nat.sInf_mem (s := {n : ℕ | ((2 : ℝ) ^ n)⁻¹ ≤ (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4)}) ⟨n, ?_⟩
  show ((2 : ℝ) ^ n)⁻¹ ≤ _
  rw [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; exact hn.le

theorem hl_pn0 (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hw : 0 < ε / (M * Del nm a b)) :
    hl nm a b (pn0 nm a b M ε) ≤ Del nm a b / 2 * (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) := by
  have := pn0_spec hw
  have hD := Del_pos (nm := nm) hab hd
  unfold hl
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem two_pow_pn0 (hw : 0 < ε / (M * Del nm a b)) (hw1 : (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) < 1) :
    (2 : ℝ) ^ (pn0 nm a b M ε) * (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4) ≤ 2 := by
  have hs := pn0_spec hw
  have h0 : pn0 nm a b M ε ≠ 0 := by
    intro h0
    rw [h0] at hs; simp at hs; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hnot : m ∉ {n : ℕ | ((2 : ℝ) ^ n)⁻¹ ≤ (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4)} :=
    Nat.notMem_of_lt_sInf (by
      show m < pn0 nm a b M ε
      omega)
  simp only [Set.mem_setOf_eq, not_le] at hnot
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have := mul_lt_mul_of_pos_left hnot h2
  rw [mul_inv_cancel₀ h2.ne'] at this
  rw [hm, Nat.succ_eq_add_one, pow_succ]
  linarith

theorem pA_ge_one (hab : ∀ k, a k < b k) (hd : 1 ≤ d) : 1 ≤ pA nm a b M ε := by
  rw [pA_eq hab hd]
  have h4 := pLam_ge (nm := nm) (a := a) (b := b) (M := M) (ε := ε)
  have hms := minSide_pos hab hd
  have hle := minSide_le_Del (nm := nm) hab hd
  have h1 : 5 / 2 ≤ 5 * Del nm a b / (2 * minSide a b) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith

/-- for small ε the parameters of the method satisfy all the conditions `Good` -/
theorem eventually_good (h : Hyp nm a b f M K) (hK : 0 < K) :
    ∃ r0 τf : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ : ℝ,
      Good nm a b f M K ε (pA nm a b M ε) (pEta nm a b M ε) (pT nm a b M ε) τ τf r0 (pn0 nm a b M ε) := by
  obtain ⟨r0, hr0, hball⟩ := h.exists_ball
  obtain ⟨τf, hτf, htau⟩ := h.exists_tau hr0
  refine ⟨r0, τf, ?_⟩
  have hab := h.hab
  have hd := h.hd
  have hM := h.hM
  have hD := Del_pos (nm := nm) hab hd
  have hms := minSide_pos hab hd
  have hC : 0 < M * Del nm a b := mul_pos hM hD
  have hCDdef : (0 : ℝ) < 5 * Del nm a b / (2 * minSide a b) := by positivity
  have hv : 0 < (M * Del nm a b) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hC _
  generalize hCDe : 5 * Del nm a b / (2 * minSide a b) = CD at hCDdef
  generalize hve : (M * Del nm a b) ^ ((1 : ℝ) / 4) = v at hv
  have hk2 : 0 < M ^ 2 / (M * Del nm a b / (2 * v) * (8 * K * CD ^ 2)) := by positivity
  have hk4 : 0 < M / (K * CD * Del nm a b / v) := by positivity
  have hk5 : 0 < M ^ 2 / (8 * K * CD ^ 2) := by positivity
  have E2 := eventually_rpow_Lam_le hC (by norm_num : (0 : ℝ) < 1 / 4) 7 hk2
  have E4 := eventually_rpow_Lam_le hC (by norm_num : (0 : ℝ) < 1 / 4) 3 hk4
  have E5 := eventually_rpow_Lam_le hC (by norm_num : (0 : ℝ) < 1) 5 hk5
  have E1 := (tendsto_Lam hC).eventually (eventually_gt_atTop (M ^ 2 / (2 * K * CD ^ 2) / τf))
  filter_upwards [E2, E4, E5, E1, self_mem_nhdsWithin] with ε e2 e4 e5 e1 hε
  have hε : 0 < ε := hε
  have hw : 0 < ε / (M * Del nm a b) := div_pos hε hC
  have hh0 := hl_pn0 hab hd hw
  have hpA := pA_eq (nm := nm) (M := M) (ε := ε) hab hd
  have hside := p_hside (nm := nm) (M := M) (ε := ε) hab hd
  have hLdef : pLam nm a b M ε = Lam (M * Del nm a b) ε := rfl
  have hEta : pEta nm a b M ε = 1 / pLam nm a b M ε := rfl
  have hT : pT nm a b M ε = pLam nm a b M ε := rfl
  rw [hCDe] at hpA
  rw [hpA, hEta, hT] at hside
  rw [hpA, hEta, hT, hLdef]
  rw [hLdef] at hside
  have hL4 : 4 ≤ Lam (M * Del nm a b) ε := Lam_ge _ _
  rw [Real.div_rpow hε.le hC.le, hve] at hh0
  rw [Real.rpow_one] at e5
  generalize Lam (M * Del nm a b) ε = Λ at *
  generalize ε ^ ((1 : ℝ) / 4) = u at *

  have hΛ : 0 < Λ := by linarith
  rw [le_div_iff₀ (by positivity)] at e2 e4 e5
  have hτe : (1 / Λ) ^ 2 * M ^ 2 / (4 * K * (CD * Λ ^ 2) ^ 2) = M ^ 2 / (4 * K * CD ^ 2 * Λ ^ 6) := by
    field_simp
  refine ⟨(1 / Λ) ^ 2 * M ^ 2 / (4 * K * (CD * Λ ^ 2) ^ 2), ?_⟩
  exact
    { hyp := h
      hK := hK
      hε := hε
      hA := by
        have := pA_ge_one (nm := nm) (M := M) (ε := ε) hab hd
        rwa [pA_eq hab hd, hCDe, hLdef] at this
      hη0 := by positivity
      hη := one_div_le_one_div_of_le (by norm_num) hL4
      hT := hL4
      hball := hball
      htau := htau
      hτ0 := by positivity
      hτf := by
        rw [hτe]
        rw [div_lt_iff₀ hτf] at e1
        have h6 : Λ ≤ Λ ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
        have e : 2 * (M ^ 2 / (4 * K * CD ^ 2 * Λ ^ 6)) = M ^ 2 / (2 * K * CD ^ 2) / Λ ^ 6 := by
          field_simp; ring
        rw [e, div_lt_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right h6 hτf.le
        linarith
      hsl := by
        have e : 4 * K * ((1 / Λ) ^ 2 * M ^ 2 / (4 * K * (CD * Λ ^ 2) ^ 2)) =
            (1 / Λ * M / (CD * Λ ^ 2)) ^ 2 := by field_simp
        rw [e, Real.sqrt_sq (by positivity)]
      c2 := by
        have e : 1 / Λ * ((1 / Λ) ^ 2 * M ^ 2 / (4 * K * (CD * Λ ^ 2) ^ 2)) / 2 =
            M ^ 2 / (8 * K * CD ^ 2 * Λ ^ 7) := by field_simp; ring
        rw [e, le_div_iff₀ (by positivity)]
        calc M * hl nm a b (pn0 nm a b M ε) * (8 * K * CD ^ 2 * Λ ^ 7)
            ≤ M * (Del nm a b / 2 * (u / v)) * (8 * K * CD ^ 2 * Λ ^ 7) := by gcongr
          _ = u * Λ ^ 7 * (M * Del nm a b / (2 * v) * (8 * K * CD ^ 2)) := by ring
          _ ≤ M ^ 2 := e2
      c4 := by
        rw [show 1 / Λ * M = M / Λ by ring, le_div_iff₀ hΛ]
        calc 2 * K * (CD * Λ ^ 2) * hl nm a b (pn0 nm a b M ε) * Λ
            ≤ 2 * K * (CD * Λ ^ 2) * (Del nm a b / 2 * (u / v)) * Λ := by gcongr
          _ = u * Λ ^ 3 * (K * CD * Del nm a b / v) := by ring
          _ ≤ M := e4
      c5 := by
        rw [show 1 / Λ * M ^ 2 = M ^ 2 / Λ by ring, le_div_iff₀ hΛ]
        calc 8 * K * (CD * Λ ^ 2) ^ 2 * ε * Λ = ε * Λ ^ 5 * (8 * K * CD ^ 2) := by ring
          _ ≤ M ^ 2 := e5
      hside := hside }

end P

end CoveringDensity
