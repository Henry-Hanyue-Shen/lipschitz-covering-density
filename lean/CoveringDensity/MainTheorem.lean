import CoveringDensity.LimitOfCount
import CoveringDensity.Corollary
import CoveringDensity.CountBound

/-! # Final theorems without hypotheses on the count

`main_theorem` (Theorem 1), `nondegenerate_minimizers` (Corollary 2), `one_variable` (d = 1).
The statements are word for word those of `main_of_count`, `nondegenerate_of_count`, `one_variable_of_count` without `hcount`;
the count is `CoveringDensity.method_count_le : MethodCountBound` from `CoveringDensity.CountBound`. -/

open MeasureTheory Set Filter Topology Asymptotics

namespace CoveringDensity

theorem main_theorem {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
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
        ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
          (∀ p ∈ seqHist (nxt ε) f (n f ε), u p.1 = f p.1) →
          ∀ y ∈ Icc a b, u (out ε (seqHist (nxt ε) f (n f ε))) - u y ≤ ε) ∧
      (∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
        (∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * d1 x y) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ k : Fin d,
          |fderiv ℝ f x (Pi.single k 1) - fderiv ℝ f y (Pi.single k 1)| ≤ K * d1 x y) →
        (∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) →
        Tendsto (fun ε => (n f ε : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu d)) ∧
        Tendsto (fun ε =>
            ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
              S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
                (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
                (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu d)) ∧
        ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
          ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
            (S.card : ℝ) ≤
              (1 + δ) * nu d * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ∧
            S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * d1 x s) '' Icc a b) ≤ ε) :=
  main_of_count method_count_le hd a b hab M hM

theorem nondegenerate_minimizers {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin d → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * d1 x y)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ k : Fin d,
      |fderiv ℝ f x (Pi.single k 1) - fderiv ℝ f y (Pi.single k 1)| ≤ K * d1 x y)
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
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu d * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) ∧
    Tendsto (fun ε : ℝ => (numEvals d a b M ε f : ℝ) * ε ^ ((d : ℝ) / 2)) (𝓝[>] 0)
      (𝓝 (nu d * (M ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (d : ℝ)) * ∑ x ∈ P, (A x).det ^ (-(1 : ℝ) / 2)))) :=
  nondegenerate_of_count method_count_le hd a b hab f M K hM hK hdiff hlip hgrad hint P hPsub hmin hP A hA hexp

theorem one_variable (a b : Fin 1 → ℝ)
    (hab : ∀ k, a k < b k) (f : (Fin 1 → ℝ) → ℝ) (M K : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (hdiff : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * d1 x y)
    (hgrad : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ k : Fin 1,
      |fderiv ℝ f x (Pi.single k 1) - fderiv ℝ f y (Pi.single k 1)| ≤ K * d1 x y)
    (hint : ∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b))
    (x0 : Fin 1 → ℝ) (hx0 : x0 ∈ Icc a b) (hmin : ∀ y ∈ Icc a b, f x0 ≤ f y)
    (huniq : ∀ y ∈ Icc a b, (∀ z ∈ Icc a b, f y ≤ f z) → y = x0)
    (c : ℝ) (hc : 0 < c)
    (hexp : (fun y : Fin 1 → ℝ => f y - f x0 - c / 2 * (y 0 - x0 0) ^ 2)
        =o[𝓝 x0] (fun y => (y 0 - x0 0) ^ 2)) :
    Tendsto (fun ε : ℝ =>
        ((sInf {m : ℕ | ∃ S : Finset (Fin 1 → ℝ), (S : Set (Fin 1 → ℝ)) ⊆ Icc a b ∧
          S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin 1 → ℝ) → ℝ,
            (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * d1 x y) →
            (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) *
          Real.sqrt ε) (𝓝[>] 0) (𝓝 (Real.pi * M / Real.sqrt (2 * c))) ∧
    Tendsto (fun ε : ℝ => (numEvals 1 a b M ε f : ℝ) * Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (Real.pi * M / Real.sqrt (2 * c))) :=
  one_variable_of_count method_count_le a b hab f M K hM hK hdiff hlip hgrad hint x0 hx0 hmin huniq c hc hexp

end CoveringDensity

