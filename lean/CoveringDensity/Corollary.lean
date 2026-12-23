import CoveringDensity.LimitOfCount
import CoveringDensity.Laplace
import CoveringDensity.CoveringConstant

/-! # Corollary 2: the constant for nondegenerate minimizers

`nondegenerate_of_count`: N_f(ε) ε^(d/2) → ν M^d (2π)^(d/2) Γ(d/2)/Γ(d) Σ det(A_x)^(-1/2), and the same limit for the
number of evaluations of the method. `one_variable_of_count`: d = 1, limit π M / √(2c).
The count `MethodCountBound` is an explicit hypothesis, as in `main_of_count`. -/

open MeasureTheory Set Filter Topology Asymptotics

namespace CoveringDensity

/-- number of evaluations of the method `next nm a b M ε` on f: the first step at which it stops -/
noncomputable def numEvals {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) (f : (Fin d → ℝ) → ℝ) : ℕ :=
  sInf {n : ℕ | next nm a b M ε (seqHist (next nm a b M ε) f n) = none}

theorem numEvals_eq {d : ℕ} {nm : BoxNorm d} (hd : 1 ≤ d) {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (f : (Fin d → ℝ) → ℝ) :
    numEvals nm a b M ε f = (pts nm a b M ε f).length := by
  obtain ⟨h1, h2, -⟩ := method_run hd hab hM hε f
  have hmem : next nm a b M ε (seqHist (next nm a b M ε) f (numEvals nm a b M ε f)) = none :=
    Nat.sInf_mem (s := {n : ℕ | next nm a b M ε (seqHist (next nm a b M ε) f n) = none}) ⟨_, h2⟩
  refine le_antisymm (show numEvals nm a b M ε f ≤ _ from Nat.sInf_le h2) ?_
  by_contra hlt
  push Not at hlt
  have := h1 _ hlt
  rw [hmem] at this
  simp at this

section Cor
variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

theorem nondegenerate_core (hcount : MethodCountBound) (h : Hyp nm a b f M K) (P : Finset (Fin d → ℝ))
    (hPsub : ∀ x ∈ P, x ∈ Icc a b) (hmin : ∀ x ∈ P, ∀ y ∈ Icc a b, f x ≤ f y)
    (hP : ∀ y ∈ Icc a b, (∀ z ∈ Icc a b, f y ≤ f z) → y ∈ P)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x ∈ P, (A x).PosDef)
    (hexp : ∀ x ∈ P, (fun y => f y - f x - (1 / 2) * dotProduct (y - x) ((A x).mulVec (y - x)))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    Tendsto (fun ε : ℝ => (minQ nm a b f M ε : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu nm * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) ∧
    Tendsto (fun ε : ℝ => (numEvals nm a b M ε f : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu nm * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) := by
  have hD := laplace_limit h.hd a b h.hab f M h.hM h.contOn P
    (fun x hx => h.argmin x (hPsub x hx) (hmin x hx)) hmin hP A hA hexp
  obtain ⟨t1, t2, -⟩ := main_limits hcount h
  have hJpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Jint a b f M ε :=
    h.J_tendsto.eventually (eventually_gt_atTop 0)
  have key : ∀ z : ℝ → ℝ, Tendsto (fun ε => z ε / Jint a b f M ε) (𝓝[>] 0) (𝓝 (nu nm)) →
      Tendsto (fun ε => z ε * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
        (𝓝 (nu nm * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
          (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) *
          ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) := by
    intro z hz
    refine (hz.mul hD).congr' ?_
    filter_upwards [hJpos] with ε hε
    show z ε / Jint a b f M ε * (ε ^ ((d : ℝ) / 2) * Jint a b f M ε) = _
    have := hε.ne'
    field_simp
  refine ⟨key _ t2, (key _ t1).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [numEvals_eq h.hd h.hab h.hM hε f]

end Cor

/-- **Corollary 2**, with the count `hcount : MethodCountBound` as a hypothesis.
f as in the setting, its minimizers on D are exactly the points of the finite set P, and f has at
each x ∈ P a second-order expansion with positive definite matrix A x. Then
N_f(ε) ε^(d/2) → ν M^d (2π)^(d/2) Γ(d/2)/Γ(d) Σ_{x∈P} det(A x)^(-1/2) as ε → 0+, and the number
`numEvals nm a b M ε f` of evaluations of the method `next nm a b M ε` has the same limit. -/
theorem nondegenerate_of_count (hcount : MethodCountBound) {d : ℕ} {nm : BoxNorm d} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin d → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ndist nm x y)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
      |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ndist nm x y * nm.N v)
    (hint : ∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b))
    (P : Finset (Fin d → ℝ))
    (hPsub : ∀ x ∈ P, x ∈ Icc a b) (hmin : ∀ x ∈ P, ∀ y ∈ Icc a b, f x ≤ f y)
    (hP : ∀ y ∈ Icc a b, (∀ z ∈ Icc a b, f y ≤ f z) → y ∈ P)
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x ∈ P, (A x).PosDef)
    (hexp : ∀ x ∈ P, (fun y => f y - f x - (1 / 2) * dotProduct (y - x) ((A x).mulVec (y - x)))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) :
    Tendsto (fun ε : ℝ =>
        ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
          S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu nm * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) ∧
    Tendsto (fun ε : ℝ => (numEvals nm a b M ε f : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu nm * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) :=
  nondegenerate_core hcount ⟨hd, hab, hM, hK, hdiff, hlip, hgrad, hint⟩ P hPsub hmin hP A hA hexp

theorem const_one_aux (s2 sp sc M : ℝ) (h2 : s2 * s2 = 2) (hs2 : 0 < s2) (hsc : 0 < sc) :
    1 / 2 * (M * (s2 * sp) * sp * sc⁻¹) = sp * sp * M / (s2 * sc) := by
  have e : (1 : ℝ) / 2 = 1 / (s2 * s2) := by rw [h2]
  rw [e]
  field_simp

/-- **Corollary 2 for d = 1** (written for `Fin 1 → ℝ`): one minimizer x0, second derivative c > 0
there. Then N_f(ε) √ε → π M / √(2c), and the same for the number of evaluations of the method. -/
theorem one_variable_of_count (hcount : MethodCountBound) (nm : BoxNorm 1) (a b : Fin 1 → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin 1 → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ndist nm x y)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin 1 → ℝ,
      |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ndist nm x y * nm.N v)
    (hint : ∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b))
    (x0 : Fin 1 → ℝ) (hx0 : x0 ∈ Icc a b) (hmin : ∀ y ∈ Icc a b, f x0 ≤ f y)
    (huniq : ∀ y ∈ Icc a b, (∀ z ∈ Icc a b, f y ≤ f z) → y = x0)
    (c : ℝ) (hc : 0 < c)
    (hexp : (fun y : Fin 1 → ℝ => f y - f x0 - c / 2 * (y 0 - x0 0) ^ 2)
        =o[𝓝 x0] (fun y => (y 0 - x0 0) ^ 2)) :
    Tendsto (fun ε : ℝ =>
        ((sInf {m : ℕ | ∃ S : Finset (Fin 1 → ℝ), (S : Set (Fin 1 → ℝ)) ⊆ Icc a b ∧
          S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin 1 → ℝ) → ℝ,
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          Real.sqrt ε) (𝓝[>] 0) (𝓝 (Real.pi * M / Real.sqrt (2 * c))) ∧
    Tendsto (fun ε : ℝ => (numEvals nm a b M ε f : ℝ) * Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (Real.pi * M / Real.sqrt (2 * c))) := by
  have hn : ∀ v : Fin 1 → ℝ, ‖v‖ = |v 0| := fun v =>
    le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs])
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0)
  have hexp' : ∀ x ∈ ({x0} : Finset (Fin 1 → ℝ)),
      (fun y => f y - f x - (1 / 2) *
        dotProduct (y - x) ((Matrix.diagonal fun _ : Fin 1 => c).mulVec (y - x)))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
    intro x hx
    rw [Finset.mem_singleton.1 hx]
    have e1 : (fun y : Fin 1 → ℝ => f y - f x0 - (1 / 2) *
        dotProduct (y - x0) ((Matrix.diagonal fun _ : Fin 1 => c).mulVec (y - x0))) =
        fun y => f y - f x0 - c / 2 * (y 0 - x0 0) ^ 2 := by
      funext y
      simp [dotProduct, Matrix.mulVec_diagonal]
      ring
    have e2 : (fun y : Fin 1 → ℝ => ‖y - x0‖ ^ 2) = fun y => (y 0 - x0 0) ^ 2 := by
      funext y
      rw [hn, sq_abs]; rfl
    rw [e1, e2]
    exact hexp
  obtain ⟨t1, t2⟩ := nondegenerate_of_count hcount le_rfl a b hab f M K hM hK hdiff hlip hgrad hint {x0}
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hx0)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hmin)
    (fun y hy hy' => Finset.mem_singleton.2 (huniq y hy hy'))
    (fun _ => Matrix.diagonal fun _ : Fin 1 => c)
    (fun _ _ => Matrix.posDef_diagonal_iff.2 fun _ => hc) hexp'
  have hval : nu nm * (M ^ 1 * (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) *
      (Real.Gamma (((1 : ℕ) : ℝ) / 2) / Real.Gamma ((1 : ℕ) : ℝ)) *
      ∑ x ∈ ({x0} : Finset (Fin 1 → ℝ)), (Matrix.diagonal fun _ : Fin 1 => c).det ^ (-(1 : ℝ) / 2)) =
      Real.pi * M / Real.sqrt (2 * c) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hcc : c ^ (-(1 : ℝ) / 2) = (Real.sqrt c)⁻¹ := by
      rw [neg_div, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
    rw [nu_dim_one nm, Finset.sum_singleton, Matrix.det_diagonal]
    simp only [Nat.cast_one, Finset.univ_unique, Finset.prod_singleton, pow_one, Real.Gamma_one,
      div_one]
    rw [hcc, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) c,
      const_one_aux _ _ _ _ h2 (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hc), hp]
  have key : ∀ z : ℝ → ℝ,
      Tendsto (fun ε => z ε * ε ^ (((1 : ℕ) : ℝ) / 2)) (𝓝[>] 0)
        (𝓝 (nu nm * (M ^ 1 * (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) *
          (Real.Gamma (((1 : ℕ) : ℝ) / 2) / Real.Gamma ((1 : ℕ) : ℝ)) *
          ∑ x ∈ ({x0} : Finset (Fin 1 → ℝ)),
            (Matrix.diagonal fun _ : Fin 1 => c).det ^ (-(1 : ℝ) / 2)))) →
      Tendsto (fun ε => z ε * Real.sqrt ε) (𝓝[>] 0) (𝓝 (Real.pi * M / Real.sqrt (2 * c))) := by
    intro z hz
    rw [← hval]
    refine hz.congr fun ε => ?_
    rw [Real.sqrt_eq_rpow]
    norm_num
  exact ⟨key _ t1, key _ t2⟩

end CoveringDensity

