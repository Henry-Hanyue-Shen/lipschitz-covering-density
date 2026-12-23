import CoveringDensity.Base
open MeasureTheory Set Filter Topology Asymptotics

namespace CoveringDensity

open scoped Matrix

/-! ## Part 1: the constant `∫ (1 + ½ uᵀAu)^(-d) du = (2π)^(d/2) Γ(d/2)/Γ(d) det(A)^(-1/2)` -/

open Real in
lemma gamma_trick {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 0 ≤ q) :
    ((1 + q) ^ d)⁻¹ = ∫ t in Ioi (0:ℝ), t ^ ((d:ℝ) - 1) * exp (-((1 + q) * t)) / Gamma d := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  rw [integral_div, integral_rpow_mul_exp_neg_mul_Ioi hdpos (by linarith),
    mul_div_assoc, div_self (Gamma_pos_of_pos hdpos).ne', mul_one, one_div,
    Real.inv_rpow (by linarith), Real.rpow_natCast]

open Real in
lemma gauss_lint {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (exp (-b * (v ⬝ᵥ v))) =
      ENNReal.ofReal ((π / b) ^ ((d:ℝ) / 2)) := by
  have hprod : ∀ v : Fin d → ℝ, exp (-b * (v ⬝ᵥ v)) = ∏ i, exp (-b * (v i) ^ 2) := by
    intro v
    rw [← Real.exp_sum]
    congr 1
    simp [dotProduct, Finset.mul_sum, sq]
  have hint : ∫ v : Fin d → ℝ, exp (-b * (v ⬝ᵥ v)) = (π / b) ^ ((d:ℝ) / 2) := by
    simp_rw [hprod]
    rw [volume_pi, integral_fintype_prod_eq_prod (f := fun _ x => exp (-b * x ^ 2))]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hpos : (0:ℝ) < (π / b) ^ ((d:ℝ) / 2) := by positivity
  rw [← hint, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_integral_ne_zero (by rw [hint]; exact hpos.ne')
  · exact Eventually.of_forall (fun _ => (exp_pos _).le)

open Real in
lemma radial_lint {d : ℕ} (hd : 1 ≤ d) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (((1 + (1/2) * (v ⬝ᵥ v)) ^ d)⁻¹) =
      ENNReal.ofReal ((2 * π) ^ ((d:ℝ) / 2) * (Gamma ((d:ℝ) / 2) / Gamma d)) := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hG : 0 < Gamma d := Gamma_pos_of_pos hdpos
  have hq : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ v := fun v => by
    simpa [dotProduct, sq] using Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  -- step 1: gamma trick pointwise
  have step1 : ∀ v : Fin d → ℝ, ENNReal.ofReal (((1 + (1/2) * (v ⬝ᵥ v)) ^ d)⁻¹) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
        (t ^ ((d:ℝ) - 1) * exp (-((1 + (1/2) * (v ⬝ᵥ v)) * t)) / Gamma d) := by
    intro v
    have hq' : 0 ≤ (1/2) * (v ⬝ᵥ v) := by have := hq v; positivity
    rw [gamma_trick hd hq', ofReal_integral_eq_lintegral_ofReal]
    · refine Integrable.of_integral_ne_zero ?_
      rw [← gamma_trick hd hq']
      positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
      intro t ht
      have : (0:ℝ) < t := ht
      positivity
  simp_rw [step1]
  -- Tonelli
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    fun_prop
  -- step 2: factor and evaluate the Gaussian
  have step2 : ∀ t ∈ Ioi (0:ℝ), ∫⁻ v : Fin d → ℝ, ENNReal.ofReal
        (t ^ ((d:ℝ) - 1) * exp (-((1 + (1/2) * (v ⬝ᵥ v)) * t)) / Gamma d) =
      ENNReal.ofReal ((2 * π) ^ ((d:ℝ) / 2) / Gamma d * (exp (-t) * t ^ ((d:ℝ) / 2 - 1))) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hfac : ∀ v : Fin d → ℝ,
        t ^ ((d:ℝ) - 1) * exp (-((1 + (1/2) * (v ⬝ᵥ v)) * t)) / Gamma d =
        (t ^ ((d:ℝ) - 1) * exp (-t) / Gamma d) * exp (-(t/2) * (v ⬝ᵥ v)) := by
      intro v
      have : -((1 + (1/2) * (v ⬝ᵥ v)) * t) = -t + (-(t/2) * (v ⬝ᵥ v)) := by ring
      rw [this, Real.exp_add]
      ring
    simp_rw [hfac]
    simp_rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ t ^ ((d:ℝ) - 1) * exp (-t) / Gamma d)]
    rw [lintegral_const_mul _ (by fun_prop), gauss_lint (by positivity : (0:ℝ) < t / 2),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : π / (t / 2) = (2 * π) / t := by field_simp
    rw [h1, Real.div_rpow (by positivity) ht0.le]
    have h2 : t ^ ((d:ℝ) / 2 - 1) = t ^ ((d:ℝ) - 1) / t ^ ((d:ℝ) / 2) := by
      rw [← Real.rpow_sub ht0]; ring_nf
    rw [h2]
    have : 0 < t ^ ((d:ℝ) / 2) := by positivity
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi step2]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, ← Gamma_eq_integral (by positivity)]
    congr 1
    ring
  · exact (GammaIntegral_convergent (by positivity)).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
    intro t ht
    have : (0:ℝ) < t := ht
    positivity

open scoped MatrixOrder in
lemma posDef_factor {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, A = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  exact ⟨B, by rw [hB]; rfl⟩

lemma lint_comp_matrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.det ≠ 0)
    (F : (Fin d → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ u, F (B *ᵥ u) = ENNReal.ofReal |B.det⁻¹| * ∫⁻ v, F v := by
  set L := Matrix.toLin' B
  have hL : LinearMap.det L = B.det := LinearMap.det_toLin' B
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (Fin d → ℝ))) (f := L) (by rw [hL]; exact hB)
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [← hL, ← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hF hLm]
  rfl

open Real in
lemma quad_lint {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (((1 + (1/2) * (u ⬝ᵥ (A *ᵥ u))) ^ d)⁻¹) =
      ENNReal.ofReal ((2 * π) ^ ((d:ℝ) / 2) * (Gamma ((d:ℝ) / 2) / Gamma d) *
        A.det ^ (-(1:ℝ) / 2)) := by
  obtain ⟨B, rfl⟩ := posDef_factor hA
  have hdetA : (Bᵀ * B).det = B.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; ring
  have hdA := hA.det_pos
  have hB : B.det ≠ 0 := by
    intro h; rw [hdetA, h] at hdA; simp at hdA
  have hrw : ∀ u : Fin d → ℝ, u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    intro u
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp_rw [hrw]
  rw [lint_comp_matrix B hB (fun v => ENNReal.ofReal (((1 + (1/2) * (v ⬝ᵥ v)) ^ d)⁻¹))
    (by apply Measurable.ennreal_ofReal; fun_prop), radial_lint hd,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  congr 1
  congr 1
  rw [hdetA, abs_inv, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num
  rw [Real.rpow_neg_one]

open Real in
lemma quad_integral {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∫ u : Fin d → ℝ, ((1 + (1/2) * (u ⬝ᵥ (A *ᵥ u))) ^ d)⁻¹ =
      (2 * π) ^ ((d:ℝ) / 2) * (Gamma ((d:ℝ) / 2) / Gamma d) * A.det ^ (-(1:ℝ) / 2) := by
  have hnn : ∀ u : Fin d → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    intro u; simpa using hA.posSemidef.dotProduct_mulVec_nonneg u
  rw [integral_eq_lintegral_of_nonneg_ae, quad_lint hd hA, ENNReal.toReal_ofReal]
  · have hdpos : (0:ℝ) < d := by exact_mod_cast hd
    have := Gamma_pos_of_pos hdpos
    have := Gamma_pos_of_pos (by positivity : (0:ℝ) < d / 2)
    have := hA.det_pos
    positivity
  · exact Eventually.of_forall (fun u => by have := hnn u; positivity)
  · apply Measurable.aestronglyMeasurable; fun_prop

/-! ## Part 2: local analysis near a nondegenerate minimizer -/

lemma quad_lower {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ l > 0, ∀ u : Fin d → ℝ, l * ‖u‖ ^ 2 ≤ u ⬝ᵥ (A *ᵥ u) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set φ : (Fin d → ℝ) → ℝ := fun u => u ⬝ᵥ (A *ᵥ u) with hφ
  have hφc : Continuous φ := by
    have : Continuous (fun u : Fin d → ℝ => A *ᵥ u) :=
      (Matrix.toLin' A).continuous_of_finiteDimensional
    exact continuous_id.dotProduct this
  obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hφc.continuousOn
  have hu0ne : u0 ≠ 0 := by
    rintro rfl; simp at hu0
  have hpos : 0 < φ u0 := by simpa [hφ] using hA.dotProduct_mulVec_pos hu0ne
  refine ⟨φ u0, hpos, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hφ]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := isMinOn_iff.mp hmin _ hmem
  have hscale : φ (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * φ u := by
    simp only [hφ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hscale] at h1
  have h2 : 0 < ‖u‖ ^ 2 := by positivity
  calc φ u0 * ‖u‖ ^ 2 ≤ ((‖u‖⁻¹) ^ 2 * φ u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
    _ = φ u := by field_simp

lemma local_lower {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hexp : (fun y => f y - f x - (1 / 2) * ((y - x) ⬝ᵥ (A *ᵥ (y - x))))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    ∃ c > 0, ∃ r0 > 0, ∀ y ∈ Metric.closedBall x r0, c * ‖y - x‖ ^ 2 ≤ f y - f x := by
  obtain ⟨l, hl, hQ⟩ := quad_lower hd hA
  have h := hexp.def (by positivity : 0 < l / 4)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨l / 4, by positivity, δ / 2, by positivity, fun y hy => ?_⟩
  have hy' : dist y x < δ := lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith)
  have h3 := hball hy'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖y - x‖ ^ 2)] at h3
  have hq := hQ (y - x)
  have := (abs_le.mp h3).1
  linarith

lemma bound_integrable {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Fin d → ℝ => ((1 + c * ‖u‖ ^ 2) ^ d)⁻¹) := by
  set k := min 1 c with hk
  have hk0 : 0 < k := lt_min one_pos hc
  have hint := integrable_one_add_norm (E := Fin d → ℝ) (μ := volume)
    (r := 2 * (d:ℝ)) (by
      rw [Module.finrank_fin_fun]
      have : (1:ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  refine (hint.const_mul ((2 / k) ^ d)).mono' (by
    apply Continuous.aestronglyMeasurable
    refine Continuous.inv₀ (by fun_prop) (fun u => by positivity)) ?_
  refine Eventually.of_forall (fun u => ?_)
  have hpos : 0 < (1 + c * ‖u‖ ^ 2) ^ d := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  have hr : (1 + ‖u‖) ^ (-(2 * (d:ℝ))) = ((1 + ‖u‖) ^ (2 * d))⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast; ring_nf
  rw [hr]
  have hb : k / 2 * (1 + ‖u‖) ^ 2 ≤ 1 + c * ‖u‖ ^ 2 := by
    have h1 : k ≤ 1 := min_le_left _ _
    have h2 : k ≤ c := min_le_right _ _
    have h3 : (1 + ‖u‖) ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖u‖)]
    have h4 : k * (1 + ‖u‖ ^ 2) ≤ 1 + c * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    nlinarith
  have hb' : (k / 2) ^ d * (1 + ‖u‖) ^ (2 * d) ≤ (1 + c * ‖u‖ ^ 2) ^ d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hb d
  have hp2 : 0 < (1 + ‖u‖) ^ (2 * d) := by positivity
  have : (2 / k) ^ d * ((1 + ‖u‖) ^ (2 * d))⁻¹ = ((k / 2) ^ d * (1 + ‖u‖) ^ (2 * d))⁻¹ := by
    rw [mul_inv, ← inv_pow (k / 2), inv_div]
  rw [this]
  exact inv_anti₀ (by positivity) hb'

lemma local_limit {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (f : (Fin d → ℝ) → ℝ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcont : ContinuousOn f (Metric.closedBall x r))
    (hlow : ∀ y ∈ Metric.closedBall x r, c * ‖y - x‖ ^ 2 ≤ f y - f x)
    (hexp : (fun y => f y - f x - (1 / 2) * ((y - x) ⬝ᵥ (A *ᵥ (y - x))))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    Tendsto (fun ε : ℝ => ε ^ ((d:ℝ) / 2) *
        ∫ y in Metric.closedBall x r, ((f y - f x + ε) ^ d)⁻¹) (𝓝[>] 0)
      (𝓝 (∫ u, ((1 + (1 / 2) * (u ⬝ᵥ (A *ᵥ u))) ^ d)⁻¹)) := by
  set B := Metric.closedBall x r with hBdef
  have hBm : MeasurableSet B := measurableSet_closedBall
  let G : ℝ → (Fin d → ℝ) → ℝ := fun ε u =>
    indicator ((fun u => x + √ε • u) ⁻¹' B)
      (fun u => ((1 + (f (x + √ε • u) - f x) / ε) ^ d)⁻¹) u
  -- change of variables y = x + √ε u
  have key : ∀ ε > 0, ε ^ ((d:ℝ) / 2) * ∫ y in B, ((f y - f x + ε) ^ d)⁻¹ = ∫ u, G ε u := by
    intro ε hε
    set s := √ε with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 hε
    let H : (Fin d → ℝ) → ℝ := indicator B (fun y => ((1 + (f y - f x) / ε) ^ d)⁻¹)
    have hG : (fun u => G ε u) = fun u => H (x + s • u) := by
      funext u
      simp only [G, H]
      by_cases hu : x + s • u ∈ B
      · rw [Set.indicator_of_mem (show u ∈ (fun u => x + √ε • u) ⁻¹' B from hu),
          Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem (show u ∉ (fun u => x + √ε • u) ⁻¹' B from hu),
          Set.indicator_of_notMem hu]
    have h1 : ∫ u, H (x + s • u) = (s ^ d)⁻¹ * ∫ y, H y := by
      have := MeasureTheory.Measure.integral_comp_smul (μ := volume) (fun v => H (x + v)) s
      rw [this, integral_add_left_eq_self (fun v => H v) x, Module.finrank_fin_fun, smul_eq_mul,
        abs_of_pos (by positivity)]
    have h2 : ∫ y, H y = ε ^ d * ∫ y in B, ((f y - f x + ε) ^ d)⁻¹ := by
      rw [integral_indicator hBm, ← integral_const_mul]
      refine setIntegral_congr_fun hBm (fun y hy => ?_)
      have hg : 0 ≤ f y - f x := le_trans (by positivity) (hlow y hy)
      have : 1 + (f y - f x) / ε = (f y - f x + ε) / ε := by field_simp; ring
      rw [this, div_pow, inv_div]
      have : 0 < (f y - f x + ε) ^ d := by positivity
      field_simp
    rw [hG, h1, h2]
    have hsd : s ^ d = ε ^ ((d:ℝ) / 2) := by
      rw [hsdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    have hed : ε ^ d = ε ^ ((d:ℝ) / 2) * ε ^ ((d:ℝ) / 2) := by
      rw [← Real.rpow_add hε, ← Real.rpow_natCast]; ring_nf
    rw [hsd, hed]
    have : 0 < ε ^ ((d:ℝ) / 2) := by positivity
    field_simp
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ε hε => (key ε hε).symm) ?_
  -- dominated convergence
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ((1 + c * ‖u‖ ^ 2) ^ d)⁻¹) ?_ ?_ (bound_integrable hd hc) ?_
  · -- measurability
    refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
    have hε' : (0:ℝ) < ε := hε
    have hkc : Continuous (fun u : Fin d → ℝ => x + √ε • u) := by fun_prop
    have hSm : MeasurableSet ((fun u => x + √ε • u) ⁻¹' B) := hBm.preimage hkc.measurable
    show AEStronglyMeasurable (indicator _ _) _
    rw [aestronglyMeasurable_indicator_iff hSm]
    refine ContinuousOn.aestronglyMeasurable ?_ hSm
    have hfc : ContinuousOn (fun u => f (x + √ε • u)) ((fun u => x + √ε • u) ⁻¹' B) :=
      hcont.comp hkc.continuousOn (fun u hu => hu)
    refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.add
      ((hfc.sub continuousOn_const).div_const _)) _) ?_
    intro u hu
    have hg : 0 ≤ f (x + √ε • u) - f x := le_trans (by positivity) (hlow _ hu)
    positivity
  · -- bound
    refine eventually_mem_nhdsWithin.mono fun ε hε => Eventually.of_forall fun u => ?_
    have hε' : (0:ℝ) < ε := hε
    simp only [G]
    by_cases hu : x + √ε • u ∈ B
    · rw [Set.indicator_of_mem (show u ∈ (fun u => x + √ε • u) ⁻¹' B from hu)]
      have hl := hlow _ hu
      have hn : ‖x + √ε • u - x‖ ^ 2 = ε * ‖u‖ ^ 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hε'.le]
      rw [hn] at hl
      have ht : c * ‖u‖ ^ 2 ≤ (f (x + √ε • u) - f x) / ε := by
        rw [le_div_iff₀ hε']; linarith
      have h0 : 0 ≤ c * ‖u‖ ^ 2 := by positivity
      have h1 : 0 < 1 + (f (x + √ε • u) - f x) / ε := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) d)
    · rw [Set.indicator_of_notMem (show u ∉ (fun u => x + √ε • u) ⁻¹' B from hu), norm_zero]
      positivity
  · -- pointwise limit
    refine Eventually.of_forall fun u => ?_
    have hk : Tendsto (fun ε : ℝ => x + √ε • u) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous (fun ε : ℝ => x + √ε • u) := by fun_prop
      exact (this.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
    have hBO : (fun ε : ℝ => ‖x + √ε • u - x‖ ^ 2) =O[𝓝[>] 0] (fun ε => ε) := by
      refine IsBigO.of_bound (‖u‖ ^ 2) (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
      have hε' : (0:ℝ) < ε := hε
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hε'.le, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ε * ‖u‖ ^ 2),
        Real.norm_of_nonneg hε'.le]
      exact le_of_eq (mul_comm _ _)
    have hR := ((hexp.comp_tendsto hk).trans_isBigO hBO).tendsto_div_nhds_zero
    have hlim : Tendsto (fun ε : ℝ => (f (x + √ε • u) - f x) / ε) (𝓝[>] 0)
        (𝓝 ((1 / 2) * (u ⬝ᵥ (A *ᵥ u)))) := by
      have h := hR.add_const ((1 / 2) * (u ⬝ᵥ (A *ᵥ u)))
      rw [zero_add] at h
      refine h.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
      have hε' : (0:ℝ) < ε := hε
      simp only [Function.comp_apply, add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      have : √ε * (√ε * (u ⬝ᵥ (A *ᵥ u))) = ε * (u ⬝ᵥ (A *ᵥ u)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hε'.le]
      rw [this]
      field_simp
      ring
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), x + √ε • u ∈ B := hk.eventually (Metric.closedBall_mem_nhds x hr)
    have hpos : (1 + (1 / 2) * (u ⬝ᵥ (A *ᵥ u))) ^ d ≠ 0 := by
      have : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg u
      positivity
    refine (((tendsto_const_nhds.add hlim).pow d).inv₀ hpos).congr' (hev.mono fun ε hε => ?_)
    simp only [G]
    rw [Set.indicator_of_mem (show u ∈ (fun u => x + √ε • u) ⁻¹' B from hε)]

/-! ## Part 3: the main theorem -/

theorem laplace_limit {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (f : (Fin d → ℝ) → ℝ) (M : ℝ) (_hM : 0 < M)
    (hcont : ContinuousOn f (Icc a b))
    (P : Finset (Fin d → ℝ))
    (hPD : ∀ x ∈ P, x ∈ interior (Icc a b))
    (hmin : ∀ x ∈ P, ∀ y ∈ Icc a b, f x ≤ f y)
    (hP : ∀ y ∈ Icc a b, (∀ z ∈ Icc a b, f y ≤ f z) → y ∈ P)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x ∈ P, (A x).PosDef)
    (hexp : ∀ x ∈ P, (fun y => f y - f x - (1 / 2) * dotProduct (y - x) ((A x).mulVec (y - x)))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    Tendsto (fun ε : ℝ => ε ^ ((d : ℝ) / 2) *
        ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
      (𝓝[>] 0)
      (𝓝 (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) *
        ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2))) := by
  classical
  set box := Icc a b with hbox
  have hab' : a ≤ b := fun k => (hab k).le
  have hcpt : IsCompact box := isCompact_Icc
  have hne : box.Nonempty := nonempty_Icc.2 hab'
  obtain ⟨x0, hx0, hx0min⟩ := hcpt.exists_isMinOn hne hcont
  have hm : sInf (f '' box) = f x0 := by
    refine IsLeast.csInf_eq ⟨mem_image_of_mem f hx0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hx0min y hy
  set m := sInf (f '' box) with hmdef
  have hfm : ∀ y ∈ box, m ≤ f y := fun y hy => by rw [hm]; exact isMinOn_iff.mp hx0min y hy
  have hPm : ∀ x ∈ P, f x = m := fun x hx => by
    rw [hm]
    exact le_antisymm (hmin x hx x0 hx0) (isMinOn_iff.mp hx0min x (interior_subset (hPD x hx)))
  -- choose a common radius
  have hloc : ∀ x ∈ P, ∀ᶠ r in 𝓝[>] (0:ℝ), Metric.closedBall x r ⊆ box ∧
      ∃ c > 0, ∀ y ∈ Metric.closedBall x r, c * ‖y - x‖ ^ 2 ≤ f y - f x := by
    intro x hx
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 isOpen_interior x (hPD x hx)
    obtain ⟨c, hc, r0, hr0, hlow⟩ := local_lower hd (hA x hx) f x (hexp x hx)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ) hr0)] with r hr
    refine ⟨?_, c, hc, fun y hy => hlow y
      (Metric.closedBall_subset_closedBall (le_trans hr.2.le (min_le_right _ _)) hy)⟩
    intro y hy
    apply interior_subset
    apply hδsub
    have : r < δ := lt_of_lt_of_le hr.2 (le_trans (min_le_left _ _) (by linarith))
    exact Metric.closedBall_subset_ball this hy
  have hsep : ∀ x ∈ P, ∀ x' ∈ P, ∀ᶠ r in 𝓝[>] (0:ℝ), x ≠ x' → r + r < dist x x' := by
    intro x _ x' _
    by_cases h : x = x'
    · exact Eventually.of_forall (fun r h' => absurd h h')
    · have : 0 < dist x x' := dist_pos.2 h
      filter_upwards [Ioo_mem_nhdsGT (half_pos this)] with r hr
      intro _
      linarith [hr.2]
  have hall : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0 ∧ ((∀ x ∈ P, Metric.closedBall x r ⊆ box ∧
      ∃ c > 0, ∀ y ∈ Metric.closedBall x r, c * ‖y - x‖ ^ 2 ≤ f y - f x) ∧
      (∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → r + r < dist x x')) := by
    refine eventually_mem_nhdsWithin.and (((eventually_all_finset P).2 hloc).and ?_)
    exact (eventually_all_finset P).2
      (fun x hx => (eventually_all_finset P).2 (fun x' hx' => hsep x hx x' hx'))
  obtain ⟨r, hr, hrloc, hrsep⟩ := hall.exists
  have hr' : (0:ℝ) < r := hr
  -- definitions
  set h : ℝ → (Fin d → ℝ) → ℝ := fun ε y => ((f y - m + ε) ^ d)⁻¹ with hhdef
  set U := ⋃ x ∈ P, Metric.closedBall x r with hUdef
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion P (fun x _ => measurableSet_closedBall)
  have hUsub : U ⊆ box := iUnion₂_subset (fun x hx => (hrloc x hx).1)
  have hint : ∀ ε > 0, IntegrableOn (h ε) box := by
    intro ε hε
    refine ContinuousOn.integrableOn_compact hcpt ?_
    refine ContinuousOn.inv₀ (((hcont.sub continuousOn_const).add continuousOn_const).pow d) ?_
    intro y hy
    have := hfm y hy
    have : 0 < f y - m + ε := by linarith
    positivity
  have hsplit : ∀ ε > 0, ∫ y in box, h ε y =
      (∑ x ∈ P, ∫ y in Metric.closedBall x r, h ε y) + ∫ y in box \ U, h ε y := by
    intro ε hε
    rw [← integral_inter_add_sdiff hUm (hint ε hε), inter_eq_right.2 hUsub]
    congr 1
    refine integral_biUnion_finset P (fun x _ => measurableSet_closedBall) ?_
      (fun x hx => (hint ε hε).mono_set (hrloc x hx).1)
    intro x hx x' hx' hne
    exact Metric.closedBall_disjoint_closedBall (hrsep x hx x' hx' hne)
  -- local contributions
  have hlocal : ∀ x ∈ P, Tendsto (fun ε => ε ^ ((d:ℝ) / 2) * ∫ y in Metric.closedBall x r, h ε y)
      (𝓝[>] 0) (𝓝 (∫ u, ((1 + (1 / 2) * (u ⬝ᵥ (A x *ᵥ u))) ^ d)⁻¹)) := by
    intro x hx
    obtain ⟨hsub, c, hc, hlow⟩ := hrloc x hx
    have := local_limit hd x (hA x hx) f hr' hc (hcont.mono hsub) hlow (hexp x hx)
    rw [hPm x hx] at this
    exact this
  -- the remainder is negligible
  have hrem : Tendsto (fun ε => ε ^ ((d:ℝ) / 2) * ∫ y in box \ U, h ε y) (𝓝[>] 0) (𝓝 0) := by
    set K := box \ ⋃ x ∈ P, Metric.ball x r with hKdef
    have hK : IsCompact K := hcpt.diff (isOpen_biUnion (fun x _ => Metric.isOpen_ball))
    have hKsub : box \ U ⊆ K :=
      sdiff_subset_sdiff_right (iUnion₂_mono (fun x _ => Metric.ball_subset_closedBall))
    obtain ⟨c', hc', hc'K⟩ : ∃ c' > 0, ∀ y ∈ K, c' ≤ f y - m := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨1, one_pos, fun y hy => by rw [hKe] at hy; exact absurd hy (notMem_empty y)⟩
      · obtain ⟨y0, hy0, hy0min⟩ := hK.exists_isMinOn hKne (hcont.mono sdiff_subset)
        refine ⟨f y0 - m, ?_, fun y hy => by linarith [isMinOn_iff.mp hy0min y hy]⟩
        rcases (sub_nonneg.2 (hfm y0 hy0.1)).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hy0P : y0 ∈ P := hP y0 hy0.1 (fun z hz => by have := hfm z hz; linarith)
          exact hy0.2 (mem_iUnion₂.2 ⟨y0, hy0P, Metric.mem_ball_self hr'⟩)
    have hvol : volume (box \ U) < ⊤ := (measure_mono sdiff_subset).trans_lt hcpt.measure_lt_top
    have hbd : ∀ ε > 0, ‖∫ y in box \ U, h ε y‖ ≤ (c' ^ d)⁻¹ * volume.real (box \ U) := by
      intro ε hε
      refine norm_setIntegral_le_of_norm_le_const hvol (fun y hy => ?_)
      have h1 := hc'K y (hKsub hy)
      have h2 : 0 < f y - m + ε := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc'.le (by linarith) d)
    have hpow : Tendsto (fun ε : ℝ => ε ^ ((d:ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hdpos : (0:ℝ) < (d:ℝ) / 2 := by
        have : (1:ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have := (Real.continuousAt_rpow_const 0 ((d:ℝ) / 2) (Or.inr hdpos.le)).tendsto
      rw [Real.zero_rpow hdpos.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun ε : ℝ => ε ^ ((d:ℝ) / 2) * ((c' ^ d)⁻¹ * volume.real (box \ U)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow.mul_const ((c' ^ d)⁻¹ * volume.real (box \ U))
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun ε hε => ?_) hlim0
    have hε' : (0:ℝ) < ε := hε
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbd ε hε') (by positivity)
  have hmain : Tendsto (fun ε => ε ^ ((d:ℝ) / 2) * ∫ y in box, h ε y) (𝓝[>] 0)
      (𝓝 (∑ x ∈ P, ∫ u, ((1 + (1 / 2) * (u ⬝ᵥ (A x *ᵥ u))) ^ d)⁻¹)) := by
    have := (tendsto_finsetSum P hlocal).add hrem
    rw [add_zero] at this
    refine this.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    dsimp only
    rw [hsplit ε hε, mul_add, Finset.mul_sum]
  have hfinal := hmain.const_mul (M ^ d)
  have hval : M ^ d * ∑ x ∈ P, ∫ u, ((1 + (1 / 2) * (u ⬝ᵥ (A x *ᵥ u))) ^ d)⁻¹ =
      M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) *
        ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2) := by
    rw [Finset.sum_congr rfl (fun x hx => quad_integral hd (hA x hx)), ← Finset.mul_sum]
    ring
  rw [hval] at hfinal
  refine hfinal.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  rw [← mul_assoc, mul_comm (M ^ d), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hhdef]
  rw [div_pow, inv_div, div_eq_mul_inv]

end CoveringDensity
