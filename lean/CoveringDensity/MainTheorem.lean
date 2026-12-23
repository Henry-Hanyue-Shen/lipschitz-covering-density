import CoveringDensity.LimitOfCount
import CoveringDensity.Corollary
import CoveringDensity.CountBound

/-! # Final theorems without hypotheses on the count

`main_theorem` (Theorem 1), `nondegenerate_minimizers` (Corollary 2), `one_variable` (d = 1), for a
general norm `nm : BoxNorm d`; then the specializations `main_theorem_lp`, `main_theorem_sup`,
`nondegenerate_minimizers_lp`, `nondegenerate_minimizers_sup` to the ℓ^p norms, 1 ≤ p ≤ ∞.
The statements are word for word those of `main_of_count`, `nondegenerate_of_count`, `one_variable_of_count` without `hcount`;
the count is `CoveringDensity.method_count_le : MethodCountBound` from `CoveringDensity.CountBound`. -/

open MeasureTheory Set Filter Topology Asymptotics

namespace CoveringDensity

/-- **Theorem 1** for a norm `nm : BoxNorm d` (every ℓ^p norm, 1 ≤ p ≤ ∞, is one: `lpNorm`,
`supNorm`).  `ndist nm x y = nm.N (x - y)` is the distance and ν = `nu nm`.  The hypothesis on the
gradient, `|∇f(x)·v − ∇f(y)·v| ≤ K ‖x − y‖ ‖v‖` for all v, says that the dual norm of
∇f(x) − ∇f(y) is at most K ‖x − y‖.  First part: a sequential method (`nxt`, `out`), fixed before
f, that stops on every f, samples in D and returns a sampled point with the least value that is
correct to within ε for every M-Lipschitz function with the same samples.  Second part: for f as
in the setting, its number of samples and the least number of samples N_f(ε), both divided by
J_ε, tend to ν. -/
theorem main_theorem {d : ℕ} (nm : BoxNorm d) (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (M : ℝ) (hM : 0 < M) :
    ∃ (nxt : ℝ → List ((Fin d → ℝ) × ℝ) → Option (Fin d → ℝ))
      (out : ℝ → List ((Fin d → ℝ) × ℝ) → (Fin d → ℝ))
      (n : ((Fin d → ℝ) → ℝ) → ℝ → ℕ),
      (∀ ε > 0, ∀ f : (Fin d → ℝ) → ℝ,
        (∀ i < n f ε, (nxt ε (seqHist (nxt ε) f i)).isSome) ∧
        nxt ε (seqHist (nxt ε) f (n f ε)) = none ∧
        (seqHist (nxt ε) f (n f ε)).length = n f ε ∧
        (∀ p ∈ seqHist (nxt ε) f (n f ε), p.1 ∈ Icc a b) ∧
        (∃ p ∈ seqHist (nxt ε) f (n f ε), p.1 = out ε (seqHist (nxt ε) f (n f ε)) ∧
          ∀ q ∈ seqHist (nxt ε) f (n f ε), p.2 ≤ q.2) ∧
        ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
          (∀ p ∈ seqHist (nxt ε) f (n f ε), u p.1 = f p.1) →
          ∀ y ∈ Icc a b, u (out ε (seqHist (nxt ε) f (n f ε))) - u y ≤ ε) ∧
      (∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
        (∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ndist nm x y) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
          |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ndist nm x y * nm.N v) →
        (∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) →
        Tendsto (fun ε => (n f ε : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu nm)) ∧
        Tendsto (fun ε =>
            ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
              S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
                (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
                (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu nm)) ∧
        ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
          ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
            (S.card : ℝ) ≤
              (1 + δ) * nu nm * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ∧
            S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * ndist nm x s) '' Icc a b) ≤ ε) :=
  main_of_count method_count_le hd a b hab M hM

/-- **Corollary 2** for a norm `nm : BoxNorm d`: finitely many minimizers with positive definite
Hessians `A x`.  The Hessian part does not depend on the norm; the norm enters through ν. -/
theorem nondegenerate_minimizers {d : ℕ} (nm : BoxNorm d) (hd : 1 ≤ d) (a b : Fin d → ℝ)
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
  nondegenerate_of_count method_count_le hd a b hab f M K hM hK hdiff hlip hgrad hint P hPsub hmin hP A hA hexp

/-- **One variable.** For d = 1 every norm of the class is |x| and ν = 1/2 (`nu_dim_one`). -/
theorem one_variable (nm : BoxNorm 1) (a b : Fin 1 → ℝ)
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
      (𝓝 (Real.pi * M / Real.sqrt (2 * c))) :=
  one_variable_of_count method_count_le nm a b hab f M K hM hK hdiff hlip hgrad hint x0 hx0 hmin huniq c hc hexp

/-! ### Specializations: the ℓ^p norms, 1 ≤ p < ∞, and the sup norm (p = ∞)

In these statements the distance is written out: `(∑ k, |x k - y k| ^ p) ^ (1 / p)` for ℓ^p and
`‖x - y‖` (the sup norm of `Fin d → ℝ`) for p = ∞, where moreover ν = 2^(−d). -/

/-- **Theorem 1 for the ℓ^p norm**, 1 ≤ p < ∞; ν = `nu (lpNorm d p hp)`. -/
theorem main_theorem_lp {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (M : ℝ) (hM : 0 < M) :
    ∃ (nxt : ℝ → List ((Fin d → ℝ) × ℝ) → Option (Fin d → ℝ))
      (out : ℝ → List ((Fin d → ℝ) × ℝ) → (Fin d → ℝ))
      (n : ((Fin d → ℝ) → ℝ) → ℝ → ℕ),
      (∀ ε > 0, ∀ f : (Fin d → ℝ) → ℝ,
        (∀ i < n f ε, (nxt ε (seqHist (nxt ε) f i)).isSome) ∧
        nxt ε (seqHist (nxt ε) f (n f ε)) = none ∧
        (seqHist (nxt ε) f (n f ε)).length = n f ε ∧
        (∀ p ∈ seqHist (nxt ε) f (n f ε), p.1 ∈ Icc a b) ∧
        (∃ p ∈ seqHist (nxt ε) f (n f ε), p.1 = out ε (seqHist (nxt ε) f (n f ε)) ∧
          ∀ q ∈ seqHist (nxt ε) f (n f ε), p.2 ≤ q.2) ∧
        ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * (∑ k, |x k - y k| ^ p) ^ (1 / p)) →
          (∀ p ∈ seqHist (nxt ε) f (n f ε), u p.1 = f p.1) →
          ∀ y ∈ Icc a b, u (out ε (seqHist (nxt ε) f (n f ε))) - u y ≤ ε) ∧
      (∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
        (∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * (∑ k, |x k - y k| ^ p) ^ (1 / p)) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
          |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * (∑ k, |x k - y k| ^ p) ^ (1 / p) * (∑ k, |v k| ^ p) ^ (1 / p)) →
        (∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) →
        Tendsto (fun ε => (n f ε : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu (lpNorm d p hp))) ∧
        Tendsto (fun ε =>
            ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
              S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
                (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * (∑ k, |x k - y k| ^ p) ^ (1 / p)) →
                (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu (lpNorm d p hp))) ∧
        ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
          ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
            (S.card : ℝ) ≤
              (1 + δ) * nu (lpNorm d p hp) * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ∧
            S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * (∑ k, |x k - s k| ^ p) ^ (1 / p)) '' Icc a b) ≤ ε) :=
  main_theorem (lpNorm d p hp) hd a b hab M hM

/-- **Theorem 1 for the sup norm** (p = ∞); here ν = 2^(−d). -/
theorem main_theorem_sup {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (M : ℝ) (hM : 0 < M) :
    ∃ (nxt : ℝ → List ((Fin d → ℝ) × ℝ) → Option (Fin d → ℝ))
      (out : ℝ → List ((Fin d → ℝ) × ℝ) → (Fin d → ℝ))
      (n : ((Fin d → ℝ) → ℝ) → ℝ → ℕ),
      (∀ ε > 0, ∀ f : (Fin d → ℝ) → ℝ,
        (∀ i < n f ε, (nxt ε (seqHist (nxt ε) f i)).isSome) ∧
        nxt ε (seqHist (nxt ε) f (n f ε)) = none ∧
        (seqHist (nxt ε) f (n f ε)).length = n f ε ∧
        (∀ p ∈ seqHist (nxt ε) f (n f ε), p.1 ∈ Icc a b) ∧
        (∃ p ∈ seqHist (nxt ε) f (n f ε), p.1 = out ε (seqHist (nxt ε) f (n f ε)) ∧
          ∀ q ∈ seqHist (nxt ε) f (n f ε), p.2 ≤ q.2) ∧
        ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ‖x - y‖) →
          (∀ p ∈ seqHist (nxt ε) f (n f ε), u p.1 = f p.1) →
          ∀ y ∈ Icc a b, u (out ε (seqHist (nxt ε) f (n f ε))) - u y ≤ ε) ∧
      (∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
        (∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ‖x - y‖) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
          |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ‖x - y‖ * ‖v‖) →
        (∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) →
        Tendsto (fun ε => (n f ε : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (1 / 2 ^ d)) ∧
        Tendsto (fun ε =>
            ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
              S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
                (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ‖x - y‖) →
                (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (1 / 2 ^ d)) ∧
        ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
          ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
            (S.card : ℝ) ≤
              (1 + δ) * (1 / 2 ^ d) * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ∧
            S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * ‖x - s‖) '' Icc a b) ≤ ε) :=
  by
  have h := main_theorem (supNorm d) hd a b hab M hM
  rw [nu_supNorm] at h
  exact h

/-- **Corollary 2 for the ℓ^p norm**, 1 ≤ p < ∞. -/
theorem nondegenerate_minimizers_lp {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin d → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * (∑ k, |x k - y k| ^ p) ^ (1 / p))
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
      |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * (∑ k, |x k - y k| ^ p) ^ (1 / p) * (∑ k, |v k| ^ p) ^ (1 / p))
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
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * (∑ k, |x k - y k| ^ p) ^ (1 / p)) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu (lpNorm d p hp) * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) ∧
    Tendsto (fun ε : ℝ => (numEvals (lpNorm d p hp) a b M ε f : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu (lpNorm d p hp) * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) :=
  nondegenerate_minimizers (lpNorm d p hp) hd a b hab f M K hM hK hdiff hlip hgrad hint P hPsub hmin hP A hA hexp

/-- **Corollary 2 for the sup norm** (p = ∞); here ν = 2^(−d). -/
theorem nondegenerate_minimizers_sup {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin d → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ‖x - y‖)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
      |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ‖x - y‖ * ‖v‖)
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
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ‖x - y‖) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 ((1 / 2 ^ d) * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) ∧
    Tendsto (fun ε : ℝ => (numEvals (supNorm d) a b M ε f : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 ((1 / 2 ^ d) * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) :=
  by
  have h := nondegenerate_minimizers (supNorm d) hd a b hab f M K hM hK hdiff hlip hgrad hint P hPsub hmin hP A hA hexp
  rw [nu_supNorm] at h
  exact h

end CoveringDensity

