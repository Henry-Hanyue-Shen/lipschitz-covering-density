import CoveringDensity.Base

open MeasureTheory Set Filter Topology

namespace CoveringDensity

theorem d1_single {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    d1 (x - t • (Pi.single k (1 : ℝ) : Fin d → ℝ)) x = |t| := by
  unfold d1
  simp [Pi.single_apply, apply_ite (fun r : ℝ => |r|)]

theorem d1_self' {d : ℕ} (x : Fin d → ℝ) : d1 x x = 0 := by simp [d1]

theorem descent_arith {K t g A B C : ℝ} (hK : 0 < K) (ht : t = g / K)
    (h1 : A + t * g - K * t ^ 2 / 2 ≤ B) (h2 : C ≤ A) : g ^ 2 ≤ 2 * K * (B - C) := by
  have e : t * g - K * t ^ 2 / 2 = g ^ 2 / (2 * K) := by
    rw [ht]; field_simp; ring
  have h3 : g ^ 2 / (2 * K) ≤ B - C := by linarith
  rw [div_le_iff₀ (by linarith)] at h3
  linarith

theorem descent_deriv_arith {K t p g u : ℝ} (_hu : 0 ≤ u) (hb : |p - g| ≤ K * (u * |t|)) :
    -(t * (p - g)) - K * t ^ 2 * u ≤ 0 := by
  have h1 : -(t * (p - g)) ≤ |t| * |p - g| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : |t| * |p - g| ≤ |t| * (K * (u * |t|)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h3 : |t| * (K * (u * |t|)) = K * t ^ 2 * u := by
    rw [← sq_abs t]; ring
  linarith

section Descent

variable {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

/-- descent lemma: near the minimizers, |∂_k f(x)|² ≤ 2K e(x) -/
theorem Hyp.descent (h : Hyp d a b f M K) (hKpos : 0 < K) {r0 : ℝ}
    (hball : ∀ xs ∈ Xstar a b f, ∀ x, d1 x xs < r0 → x ∈ Icc a b)
    {x xs : Fin d → ℝ} (hx : x ∈ Icc a b) (hxs : xs ∈ Xstar a b f) (hxr : d1 x xs < r0 / 2) (k : Fin d) :
    pd f x k ^ 2 ≤ 2 * K * (f x - f xs) := by
  set g := pd f x k with hg
  set t := g / K with ht
  set x' := x - t • (Pi.single k (1 : ℝ) : Fin d → ℝ) with hx'
  have hgb : |g| ≤ K * d1 x xs := h.pd_le hxs hx k
  have htb : |t| ≤ d1 x xs := by
    rw [ht, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]; linarith
  have hx'D : x' ∈ Icc a b := by
    refine hball xs hxs x' ?_
    have := d1_triangle x' x xs
    rw [hx', d1_single] at this
    linarith
  have hdir : x' - x = -(t • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
    rw [hx']; abel
  set G : ℝ → ℝ := fun u => f (x + u • (x' - x)) + t * g * u - K * t ^ 2 / 2 * u ^ 2
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt G (fderiv ℝ f (x + u • (x' - x)) (x' - x) +
      t * g - K * t ^ 2 / 2 * (2 * u)) u := by
    intro u hu
    have h1 := h.seg_deriv hx'D hx hu.1 hu.2
    have h2 := ((hasDerivAt_pow 2 u).const_mul (K * t ^ 2 / 2))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
    have h3 := (hasDerivAt_id u).const_mul (t * g)
    exact ((h1.add h3).sub h2).congr_deriv (by simp)
  have hcont : ContinuousOn G (Icc 0 1) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (interior (Icc 0 1)) := fun u hu =>
    (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn G (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff fun u hu => ?_
    have hu' := interior_subset hu
    rw [(hderiv u hu').deriv]
    have hseg := segment_mem hx'D hx hu'.1 hu'.2
    have hb : |pd f (x + u • (x' - x)) k - g| ≤ K * (u * |t|) := by
      refine (h.grad _ hseg x hx k).trans (le_of_eq ?_)
      rw [d1_smul_sub, hx', d1_single, abs_of_nonneg hu'.1]
    have hf : fderiv ℝ f (x + u • (x' - x)) (x' - x) = -(t * pd f (x + u • (x' - x)) k) := by
      rw [hdir, map_neg, map_smul, smul_eq_mul]; rfl
    rw [hf]
    have := descent_deriv_arith hu'.1 hb
    linarith
  have hG := hanti (by simp) (by simp) (zero_le_one : (0 : ℝ) ≤ 1)
  have e1 : G 1 = f x' + t * g - K * t ^ 2 / 2 := by simp [G]
  have e0 : G 0 = f x := by simp [G]
  rw [e1, e0] at hG
  exact descent_arith hKpos ht hG (hxs.2 x' hx'D)

/-- τ_f: points with small excess are within r0/2 of X* -/
theorem Hyp.exists_tau (h : Hyp d a b f M K) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ τf > 0, ∀ x ∈ Icc a b, f x - sInf (f '' Icc a b) < τf → ∃ xs ∈ Xstar a b f, d1 x xs < r0 / 2 := by
  set F := Icc a b ∩ ⋂ xs ∈ Xstar a b f, {x | r0 / 2 ≤ d1 x xs} with hF
  have hFc : IsCompact F := isCompact_Icc.inter_right
    (isClosed_biInter fun xs _ => isClosed_le continuous_const (continuous_d1 xs))
  have hmemF : ∀ x ∈ Icc a b, (¬ ∃ xs ∈ Xstar a b f, d1 x xs < r0 / 2) → x ∈ F := by
    intro x hx hn
    refine ⟨hx, mem_iInter₂.2 fun xs hxs => ?_⟩
    simp only [mem_setOf_eq]
    by_contra hc
    exact hn ⟨xs, hxs, lt_of_not_ge hc⟩
  by_cases hne : F.Nonempty
  · obtain ⟨x0, hx0F, hmin⟩ := hFc.exists_isMinOn hne (h.contOn.mono inter_subset_left)
    refine ⟨f x0 - sInf (f '' Icc a b), ?_, ?_⟩
    · by_contra hc
      have hx0s : x0 ∈ Xstar a b f := ⟨hx0F.1, fun y hy => by
        have := h.m_le hy; linarith⟩
      have := (mem_iInter₂.1 hx0F.2) x0 hx0s
      simp only [mem_setOf_eq, d1_self'] at this
      linarith
    · intro x hx hlt
      by_contra hn
      have := hmin (hmemF x hx hn)
      simp only [mem_setOf_eq] at this
      linarith
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hn
    exact hne ⟨x, hmemF x hx hn⟩

/-- slope bound on a convex set of small excess -/
theorem Hyp.slope_small (h : Hyp d a b f M K) (hKpos : 0 < K) {r0 τf τ : ℝ}
    (hball : ∀ xs ∈ Xstar a b f, ∀ x, d1 x xs < r0 → x ∈ Icc a b)
    (htau : ∀ x ∈ Icc a b, f x - sInf (f '' Icc a b) < τf → ∃ xs ∈ Xstar a b f, d1 x xs < r0 / 2)
    (hτ : 2 * τ < τf) (_hτ0 : 0 ≤ τ) {x y : Fin d → ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, f (y + t • (x - y)) - sInf (f '' Icc a b) ≤ 2 * τ) :
    |f x - f y| ≤ Real.sqrt (4 * K * τ) * d1 x y := by
  refine h.mv hx hy fun t ht k => ?_
  have hz := segment_mem hx hy ht.1 ht.2
  have he := hseg t ht
  obtain ⟨xs, hxs, hd⟩ := htau _ hz (by linarith)
  have hdesc := h.descent hKpos hball hz hxs hd k
  rw [h.m_eq hxs] at he
  refine Real.abs_le_sqrt (hdesc.trans ?_)
  have : 2 * K * (f (y + t • (x - y)) - f xs) ≤ 2 * K * (2 * τ) :=
    mul_le_mul_of_nonneg_left he (by linarith)
  linarith

end Descent

end CoveringDensity

