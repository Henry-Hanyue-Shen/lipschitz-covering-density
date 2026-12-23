import CoveringDensity.CountLeaves

/-! Count of evaluations, block 4: integrals of R^(-d) over the (disjoint) leaves nm of level > n0. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section C4
open scoped Classical

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε A η T τ τf r0 : ℝ} {n0 : ℕ}

namespace Good

variable (G : Good nm a b f M K ε A η T τ τf r0 n0)
include G

/-- on a leaf of level > n0:  |Q| / ((1+3η/2)ρ)^d ≤ ∫_Q R^(-d) -/
theorem leaf_int_lower {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f (k + 1)) :
    ∏ i, (cside a b (n0 + (k + 1)) i /
        ((1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)))) ≤
      ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
  have hab := G.hab
  have hjA := leaves_subset _ hj
  have hjv := Act_valid hab (k + 1) hjA
  have hρ := G.rho_pos hjA
  have hη0 := G.hη0
  have hR := (G.leaf_succ hj).2.2
  generalize rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) = ρ at *
  have hc : 0 < (1 + 3 * η / 2) * ρ := by positivity
  have hsub : cellO a b (n0 + (k + 1)) j ⊆ Icc a b :=
    (cellO_subset_cell _ _).trans (cell_subset hab hjv)
  have hvol : volume (cellO a b (n0 + (k + 1)) j) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  have e : ∏ i, (cside a b (n0 + (k + 1)) i / ((1 + 3 * η / 2) * ρ)) =
      (volume (cellO a b (n0 + (k + 1)) j)).toReal * (((1 + 3 * η / 2) * ρ) ^ d)⁻¹ := by
    rw [volume_cellO hab, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_eq_mul_inv]
  rw [e]
  calc (volume (cellO a b (n0 + (k + 1)) j)).toReal * (((1 + 3 * η / 2) * ρ) ^ d)⁻¹
      = ∫ _y in cellO a b (n0 + (k + 1)) j, (((1 + 3 * η / 2) * ρ) ^ d)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
        refine setIntegral_mono_on (integrableOn_const hvol)
          ((G.hyp.integrableOn_g G.hε).mono_set hsub) (measurableSet_cellO _ _) (fun x hx => ?_)
        have hpos := G.hyp.Rf_pos G.hε (hsub hx)
        exact inv_anti₀ (pow_pos hpos d)
          (pow_le_pow_left₀ hpos.le (hR x (cellO_subset_cell _ _ hx)) d)

/-- the leaves nm of level > n0 are disjoint: their integrals sum to at most J -/
theorem leaf_ints_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
      ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ ≤ Jint a b f M ε := by
  have hab := G.hab
  let S : Finset (Σ _ : ℕ, (Fin d → ℕ)) :=
    (Finset.range N).sigma (fun k => leaves nm a b M ε A n0 f (k + 1))
  let s : (Σ _ : ℕ, (Fin d → ℕ)) → Set (Fin d → ℝ) := fun x => cellO a b (n0 + (x.1 + 1)) x.2
  have hmem : ∀ x ∈ S, x.2 ∈ leaves nm a b M ε A n0 f (x.1 + 1) := by
    intro x hx
    exact (Finset.mem_sigma.1 hx).2
  have hsub : ∀ x ∈ S, s x ⊆ Icc a b := by
    intro x hx
    exact (cellO_subset_cell _ _).trans
      (cell_subset hab (Act_valid hab (x.1 + 1) (leaves_subset _ (hmem x hx))))
  have hmeas : ∀ x ∈ S, MeasurableSet (s x) := fun x _ => measurableSet_cellO _ _
  have hdisj : Set.Pairwise (↑S) (Function.onFun Disjoint s) := by
    intro x hx y hy hne
    show Disjoint (s x) (s y)
    rw [Set.disjoint_left]
    intro z hz hz'
    apply hne
    obtain ⟨h1, h2⟩ := leaf_unique hab (hmem x (Finset.mem_coe.1 hx)) (hmem y (Finset.mem_coe.1 hy)) hz hz'
    obtain ⟨k, j⟩ := x
    obtain ⟨k', j'⟩ := y
    simp only at h1 h2
    have hk : k = k' := by omega
    subst hk
    subst h2
    rfl
  have hint : ∀ x ∈ S, IntegrableOn (fun y => (Rf a b f M ε y ^ d)⁻¹) (s x) :=
    fun x hx => (G.hyp.integrableOn_g G.hε).mono_set (hsub x hx)
  calc ∑ k ∈ Finset.range N, ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
        ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹
      = ∑ x ∈ S, ∫ y in s x, (Rf a b f M ε y ^ d)⁻¹ :=
        Finset.sum_sigma' (Finset.range N) (fun k => leaves nm a b M ε A n0 f (k + 1))
          (fun k j => ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹)
    _ = ∫ y in ⋃ x ∈ S, s x, (Rf a b f M ε y ^ d)⁻¹ :=
        (integral_biUnion_finset S hmeas hdisj hint).symm
    _ ≤ ∫ y in Icc a b, (Rf a b f M ε y ^ d)⁻¹ := by
        refine setIntegral_mono_set (G.hyp.integrableOn_g G.hε) ?_ ?_
        · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy => ?_)
          have := G.hyp.Rf_pos G.hε hy
          show (0 : ℝ) ≤ (Rf a b f M ε y ^ d)⁻¹
          positivity
        · exact LE.le.eventuallyLE (Set.iUnion₂_subset hsub)

theorem J_nonneg : 0 ≤ Jint a b f M ε := by
  have := G.leaf_ints_le 0
  simpa using this

end Good

end C4

end CoveringDensity
