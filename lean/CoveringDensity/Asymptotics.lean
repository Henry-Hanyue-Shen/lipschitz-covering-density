import Mathlib
open Filter Topology Set

namespace CoveringDensity

/-- Λ(ε) = max{4, ln(C/ε)} -/
noncomputable def Lam (C ε : ℝ) : ℝ := max 4 (Real.log (C / ε))

theorem Lam_ge (C ε : ℝ) : 4 ≤ Lam C ε := le_max_left _ _

theorem tendsto_Lam {C : ℝ} (hC : 0 < C) : Tendsto (fun ε => Lam C ε) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ => C / ε) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hC
    simpa [div_eq_mul_inv] using this
  have h2 := Real.tendsto_log_atTop.comp h1
  exact tendsto_atTop_mono (fun ε => le_max_right _ _) h2

lemma Lam_le_aux {C ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Lam C ε ≤ (4 + |Real.log C|) - Real.log ε := by
  have hl : Real.log ε < 0 := Real.log_neg hε hε1
  unfold Lam
  apply max_le
  · linarith [abs_nonneg (Real.log C)]
  · rcases eq_or_ne C 0 with h | h
    · subst h; simp; linarith [abs_nonneg (Real.log 0)]
    · rw [Real.log_div h hε.ne']
      linarith [le_abs_self (Real.log C)]

lemma tendsto_main {C : ℝ} (_hC : 0 < C) {s : ℝ} (hs : 0 < s) (q : ℕ) :
    Tendsto (fun ε => ε ^ s * Lam C ε ^ q) (𝓝[>] 0) (𝓝 0) := by
  have hrp : ∀ r : ℝ, 0 < r → Tendsto (fun ε : ℝ => ε ^ r) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have := Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
    have h2 : Tendsto (fun ε : ℝ => ε ^ r) (𝓝 0) (𝓝 ((0:ℝ) ^ r)) := this
    rw [Real.zero_rpow hr.ne'] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simpa using hrp s hs
  set r : ℝ := s / q with hr_def
  have hr : 0 < r := div_pos hs (by exact_mod_cast hq)
  set A : ℝ := 4 + |Real.log C|
  have hf : Tendsto (fun ε : ℝ => ε ^ r * (A - Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
    have e1 := (hrp r hr).const_mul A
    have e2 := tendsto_log_mul_rpow_nhdsGT_zero hr
    have := e1.sub e2
    simp only [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards with ε
    ring
  have hfq := hf.pow q
  rw [zero_pow hq.ne'] at hfq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have : (0:ℝ) ≤ Lam C ε := le_trans (by norm_num) (Lam_ge C ε)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hε) s) (pow_nonneg this q)
  · have hmem : Ioo (0:ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    have hL := Lam_le_aux (C := C) hε0 hε1
    have hL0 : (0:ℝ) ≤ Lam C ε := le_trans (by norm_num) (Lam_ge C ε)
    have hpow : (ε ^ r) ^ q = ε ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le, hr_def]
      congr 1
      field_simp
    rw [mul_pow, hpow]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hε0.le s)
    exact pow_le_pow_left₀ hL0 hL q

/-- every condition ε^s Λ^q ≤ c holds for small ε -/
theorem eventually_rpow_Lam_le {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] 0, ε ^ s * Lam C ε ^ q ≤ c :=
  ((tendsto_main hC hs q).eventually (gt_mem_nhds hc)).mono fun _ h => h.le

/-- same with the limit form -/
theorem tendsto_rpow_mul_Lam_pow {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) (q : ℕ) :
    Tendsto (fun ε => ε ^ s * Lam C ε ^ q) (𝓝[>] 0) (𝓝 0) :=
  tendsto_main hC hs q

/-- geometric sum: terms c q^n that are ≤ X sum to at most 2X -/
theorem geom_filter_sum {c q X : ℝ} (hc : 0 ≤ c) (hq : 2 ≤ q) (hX : 0 ≤ X) (N : ℕ) :
    ∑ n ∈ (Finset.range N).filter (fun n => c * q ^ n ≤ X), c * q ^ n ≤ 2 * X := by
  rw [Finset.sum_filter]
  suffices H : ∀ N : ℕ, (∑ n ∈ Finset.range N, if c * q ^ n ≤ X then c * q ^ n else 0) ≤ 2 * X ∧
      q * (∑ n ∈ Finset.range N, if c * q ^ n ≤ X then c * q ^ n else 0) ≤ 2 * (c * q ^ N) from
    (H N).1
  intro N
  induction N with
  | zero => simp [hX, hc]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    set S := ∑ n ∈ Finset.range n, if c * q ^ n ≤ X then c * q ^ n else 0
    have hqn : 0 ≤ c * q ^ n := mul_nonneg hc (pow_nonneg (by linarith) n)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg hc (pow_nonneg (by linarith) i)
      · exact le_refl _
    rw [pow_succ]
    split_ifs with h
    · have : 2 * S ≤ 2 * (c * q ^ n) := by nlinarith
      constructor
      · linarith
      · nlinarith
    · constructor
      · linarith
      · nlinarith

lemma prod_add_one_aux {d : ℕ} (x : Fin d → ℝ) {X : ℝ} (hX0 : 0 ≤ X) (h0 : ∀ k, 0 ≤ x k)
    (hX : ∀ k, x k ≤ X) :
    ∏ k, (x k + 1) - ∏ k, x k ≤ (X + 1) ^ d - X ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ih' := ih (fun k => x k.succ) (fun k => h0 _) (fun k => hX _)
    set P := ∏ k : Fin d, (x k.succ + 1)
    set Q := ∏ k : Fin d, x k.succ
    have hQP : Q ≤ P := Finset.prod_le_prod (fun k _ => h0 _) (fun k _ => by linarith)
    have hP : P ≤ (X + 1) ^ d := by
      have := Finset.prod_le_prod (s := Finset.univ) (f := fun k : Fin d => x k.succ + 1)
        (g := fun _ => X + 1) (fun k _ => by linarith [h0 k.succ]) (fun k _ => by linarith [hX k.succ])
      simpa using this
    have hx0 := h0 0
    have hxX := hX 0
    have e1 : x 0 * (P - Q) ≤ X * (P - Q) := mul_le_mul_of_nonneg_right hxX (by linarith)
    have e2 : X * (P - Q) ≤ X * ((X + 1) ^ d - X ^ d) := mul_le_mul_of_nonneg_left ih' hX0
    rw [pow_succ, pow_succ]
    nlinarith

/-- Π (x_k + 1) ≤ Π x_k + (X+1)^d for 0 ≤ x_k ≤ X -/
theorem prod_add_one_le {d : ℕ} (x : Fin d → ℝ) {X : ℝ} (h0 : ∀ k, 0 ≤ x k) (hX : ∀ k, x k ≤ X) :
    ∏ k, (x k + 1) ≤ ∏ k, x k + (X + 1) ^ d := by
  cases d with
  | zero => simp
  | succ d =>
    have hX0 : 0 ≤ X := le_trans (h0 0) (hX 0)
    have := prod_add_one_aux x hX0 h0 hX
    have : 0 ≤ X ^ (d + 1) := pow_nonneg hX0 _
    linarith

/-- ⌈x⌉ ≤ (1+η) x when x ≥ 1/η -/
theorem ceil_le_mul {x η : ℝ} (hη : 0 < η) (hx : 1 / η ≤ x) : (⌈x⌉₊ : ℝ) ≤ (1 + η) * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : 1 ≤ η * x := by
    rw [div_le_iff₀ hη] at hx; linarith
  have := Nat.ceil_lt_add_one hx0.le
  nlinarith

/-- ⌈x⌉ ≤ x + 1 for x ≥ 0, product form -/
theorem prod_ceil_le {d : ℕ} (x : Fin d → ℝ) (h0 : ∀ k, 0 ≤ x k) :
    (∏ k, (⌈x k⌉₊ : ℝ)) ≤ ∏ k, (x k + 1) :=
  Finset.prod_le_prod (fun _k _ => Nat.cast_nonneg _) (fun k _ => (Nat.ceil_lt_add_one (h0 k)).le)

end CoveringDensity

