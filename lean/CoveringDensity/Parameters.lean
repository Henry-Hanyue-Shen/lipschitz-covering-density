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
variable {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ)

/-- Λ = max{4, ln(MΔ/ε)} -/
noncomputable def pLam : ℝ := Lam (M * Del nm a b) ε
/-- T = Λ -/
noncomputable def pT : ℝ := pLam nm a b M ε
/-- η = 1/Λ -/
noncomputable def pEta : ℝ := 1 / pLam nm a b M ε
/-- min_k (b_k − a_k) -/
noncomputable def minSide : ℝ := ⨅ k, (b k - a k)
/-- A = 5ΔT/(2η min_k(b_k−a_k)) -/
noncomputable def pA : ℝ := 5 * Del nm a b * pT nm a b M ε / (2 * pEta nm a b M ε * minSide a b)
/-- n0 = least n with 2^(−n) ≤ (ε/(MΔ))^(1/4) -/
noncomputable def pn0 : ℕ := sInf {n : ℕ | ((2 : ℝ) ^ n)⁻¹ ≤ (ε / (M * Del nm a b)) ^ ((1 : ℝ) / 4)}
/-- an optimal cover of [0,T]^d by unit balls, n(T) balls -/
noncomputable def pCT : Finset (Fin d → ℝ) :=
  if h : ∃ C, IsCover nm (pT nm a b M ε) C ∧ C.card = ncov nm (pT nm a b M ε) then h.choose else ∅
/-- first level with h_n ≤ ε/M -/
noncomputable def pnstar : ℕ := sInf {n : ℕ | hl nm a b n ≤ ε / M}

/-- all points at which the method evaluates f, in order -/
noncomputable def pts (f : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) :=
  allPts nm a b M ε (pA nm a b M ε) (pn0 nm a b M ε) (pT nm a b M ε) (pEta nm a b M ε) (pCT nm a b M ε) (pnstar nm a b M ε) f
/-- the returned point -/
noncomputable def ret (f : (Fin d → ℝ) → ℝ) : Fin d → ℝ :=
  xhat nm a b M ε (pA nm a b M ε) (pn0 nm a b M ε) (pT nm a b M ε) (pEta nm a b M ε) (pCT nm a b M ε) (pnstar nm a b M ε) f

end Params

/-- The number of evaluations of the method is at most (1 + δ) ν J_ε for small ε. Proved in `CoveringDensity.CountBound`. -/
def MethodCountBound : Prop :=
  ∀ (d : ℕ) (nm : BoxNorm d) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M K : ℝ), Hyp nm a b f M K →
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
      ((pts nm a b M ε f).length : ℝ) ≤ (1 + δ) * nu nm * Jint a b f M ε

end CoveringDensity
