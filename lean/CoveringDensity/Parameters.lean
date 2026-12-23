import CoveringDensity.Base
import CoveringDensity.Asymptotics
import CoveringDensity.Descent
import CoveringDensity.Sequential
import CoveringDensity.Method

/-! Parameters of the method. They depend on D = Icc a b, M, ε only. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section Params
open scoped Classical
variable {d : ℕ} (a b : Fin d → ℝ) (M ε : ℝ)

/-- Λ = max{4, ln(MΔ/ε)} -/
noncomputable def pLam : ℝ := Lam (M * Del a b) ε
/-- T = Λ -/
noncomputable def pT : ℝ := pLam a b M ε
/-- η = 1/Λ -/
noncomputable def pEta : ℝ := 1 / pLam a b M ε
/-- min_k (b_k − a_k) -/
noncomputable def minSide : ℝ := ⨅ k, (b k - a k)
/-- A = 5ΔT/(2η min_k(b_k−a_k)) -/
noncomputable def pA : ℝ := 5 * Del a b * pT a b M ε / (2 * pEta a b M ε * minSide a b)
/-- n0 = least n with 2^(−n) ≤ (ε/(MΔ))^(1/4) -/
noncomputable def pn0 : ℕ := sInf {n : ℕ | ((2 : ℝ) ^ n)⁻¹ ≤ (ε / (M * Del a b)) ^ ((1 : ℝ) / 4)}
/-- an optimal cover of [0,T]^d by unit balls, n(T) balls -/
noncomputable def pCT : Finset (Fin d → ℝ) :=
  if h : ∃ C, IsCover d (pT a b M ε) C ∧ C.card = ncov d (pT a b M ε) then h.choose else ∅
/-- first level with h_n ≤ ε/M -/
noncomputable def pnstar : ℕ := sInf {n : ℕ | hl a b n ≤ ε / M}

/-- all points at which the method evaluates f, in order -/
noncomputable def pts (f : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) :=
  allPts a b M ε (pA a b M ε) (pn0 a b M ε) (pT a b M ε) (pEta a b M ε) (pCT a b M ε) (pnstar a b M ε) f
/-- the returned point -/
noncomputable def ret (f : (Fin d → ℝ) → ℝ) : Fin d → ℝ :=
  xhat a b M ε (pA a b M ε) (pn0 a b M ε) (pT a b M ε) (pEta a b M ε) (pCT a b M ε) (pnstar a b M ε) f

end Params

/-- The number of evaluations of the method is at most (1 + δ) ν J_ε for small ε. Proved in `CoveringDensity.CountBound`. -/
def MethodCountBound : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M K : ℝ), Hyp d a b f M K →
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
      ((pts a b M ε f).length : ℝ) ≤ (1 + δ) * nu d * Jint a b f M ε

end CoveringDensity
