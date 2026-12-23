import CoveringDensity.CountTree
import CoveringDensity.CountIntegral

/-! Count of evaluations, block 5: the total count under `Good` (steps (ii), (iii), (v) before the limit). -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section C5
open scoped Classical

theorem sum_range_le_shift (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) (N : ℕ) :
    ∑ k ∈ Finset.range N, F k ≤ F 0 + ∑ k ∈ Finset.range N, F (k + 1) := by
  have h1 := Finset.sum_range_succ F N
  have h2 := Finset.sum_range_succ' F N
  have := hF N
  linarith

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε A η T τ τf r0 : ℝ} {n0 : ℕ}

namespace Good

variable (G : Good nm a b f M K ε A η T τ τf r0 n0)
include G

/-- Phase 1: at most 2^(d n0) + 2ηJ evaluations -/
theorem phase1_real :
    ((phase1 nm a b M ε A n0 f).length : ℝ) ≤ 2 ^ (d * n0) + 2 * η * Jint a b f M ε := by
  have h := G.phase1_count
  have hc : ((phase1 nm a b M ε A n0 f).length : ℝ) ≤ 2 ^ (d * n0) +
      2 * ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ((leaves nm a b M ε A n0 f (k + 1)).card : ℝ) := by
    exact_mod_cast h
  have hη0 := G.hη0
  have hT := G.hT
  have hT0 : 0 < T := by linarith
  have hq : 0 ≤ η / T := by positivity
  have hq1 : η / T ≤ η := div_le_self hη0.le (by linarith)
  have hd : d ≠ 0 := by have := G.hyp.hd; omega
  have hpow : (η / T) ^ d ≤ η := (pow_le_of_le_one hq (by linarith [G.hη]) hd).trans hq1
  have hleaf : ∀ k, ∀ j ∈ leaves nm a b M ε A n0 f (k + 1),
      (1 : ℝ) ≤ (η / T) ^ d * ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
    intro k j hj
    have h1 := G.leaf_int_lower hj
    have h2 : (T / η) ^ d ≤ ∏ i, (cside a b (n0 + (k + 1)) i /
        ((1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)))) := by
      calc (T / η) ^ d = ∏ _i : Fin d, (T / η) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => G.leaf_side_big hj i)
    have h3 : (η / T) ^ d * (T / η) ^ d = 1 := by
      rw [← mul_pow]
      have : η / T * (T / η) = 1 := by field_simp
      rw [this, one_pow]
    calc (1 : ℝ) = (η / T) ^ d * (T / η) ^ d := h3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  have hsum : ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ((leaves nm a b M ε A n0 f (k + 1)).card : ℝ) ≤
      (η / T) ^ d * ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
        ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := hleaf k j hj
    simpa using this
  have hJ := G.leaf_ints_le (K1 nm a b M ε A n0 f)
  have hJ0 := G.J_nonneg
  have h5 : (η / T) ^ d * ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
        ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ ≤ η * Jint a b f M ε :=
    (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (mul_le_mul_of_nonneg_right hpow hJ0)
  linarith

/-- Phase 2 -/
theorem phase2_real (CT : Finset (Fin d → ℝ)) :
    ((phase2 nm a b M ε A n0 T η CT f).length : ℝ) ≤
      2 ^ (d * n0) * ((A + 1) ^ d * CT.card) +
        ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * CT.card * Jint a b f M ε := by
  have hab := G.hab
  have hη0 := G.hη0
  have hη := G.hη
  have hT := G.hT
  have hT0 : 0 < T := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hA0 := G.hA0
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k => ∑ j ∈ leaves nm a b M ε A n0 f k,
      (∏ i, (⌈cside a b (n0 + k) i /
        (T * ((1 - η) * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k)))⌉₊ : ℝ)) * (CT.card : ℝ) :=
    ⟨_, rfl⟩
  have hlen : ((phase2 nm a b M ε A n0 T η CT f).length : ℝ) =
      ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), F k := by
    rw [phase2_length, hF]; push_cast; rfl
  have hFnn : ∀ k, 0 ≤ F k := by
    intro k; rw [hF]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hxnn : ∀ k, ∀ j ∈ leaves nm a b M ε A n0 f k, ∀ i, 0 ≤ cside a b (n0 + k) i /
        (T * ((1 - η) * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))) := by
    intro k j hj i
    have hρ := G.rho_pos (leaves_subset k hj)
    have := cside_pos hab (n0 + k) i
    positivity
  have hF0 : F 0 ≤ 2 ^ (d * n0) * ((A + 1) ^ d * CT.card) := by
    rw [hF]
    have hterm : ∀ j ∈ leaves nm a b M ε A n0 f 0,
        (∏ i, (⌈cside a b (n0 + 0) i /
          (T * ((1 - η) * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0)))⌉₊ : ℝ)) * (CT.card : ℝ)
          ≤ (A + 1) ^ d * CT.card := by
      intro j hj
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (prod_ceil_le _ (hxnn 0 j hj)).trans ?_
      calc ∏ i, (cside a b (n0 + 0) i /
            (T * ((1 - η) * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0))) + 1)
          ≤ ∏ _i : Fin d, (A + 1) := Finset.prod_le_prod
            (fun i _ => by have := hxnn 0 j hj i; linarith)
            (fun i _ => by have := G.leaf_side_le hj i; linarith)
        _ = (A + 1) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at h1
    have hcard : ((leaves nm a b M ε A n0 f 0).card : ℝ) ≤ 2 ^ (d * n0) := by
      have h2 := Finset.card_le_card (leaves_subset (nm := nm) (a := a) (b := b) (M := M) (ε := ε) (A := A)
        (n0 := n0) (f := f) 0)
      rw [Act_zero, card_allCells] at h2
      exact_mod_cast h2
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hFs : ∀ k, F (k + 1) ≤ ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * CT.card *
      ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
        ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
    intro k
    rw [hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hρ := G.rho_pos (leaves_subset _ hj)
    have h1 := G.leaf_int_lower hj
    have h2 : (∏ i, (⌈cside a b (n0 + (k + 1)) i /
          (T * ((1 - η) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))))⌉₊ : ℝ)) ≤
        ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d *
          ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
      calc (∏ i, (⌈cside a b (n0 + (k + 1)) i /
              (T * ((1 - η) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))))⌉₊ : ℝ))
          ≤ ∏ i, ((1 + η) * (cside a b (n0 + (k + 1)) i /
              (T * ((1 - η) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)))))) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => ceil_le_mul hη0 (G.leaf_side_ge hj i))
        _ = ∏ i, ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T * (cside a b (n0 + (k + 1)) i /
              ((1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            field_simp
        _ = ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * ∏ i, (cside a b (n0 + (k + 1)) i /
              ((1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg CT.card)
    calc _ ≤ _ := h3
      _ = _ := by ring
  rw [hlen]
  refine (sum_range_le_shift F hFnn _).trans ?_
  have hJ := G.leaf_ints_le (K1 nm a b M ε A n0 f)
  have hsum : ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), F (k + 1) ≤
      ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * CT.card *
        ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ∑ j ∈ leaves nm a b M ε A n0 f (k + 1),
          ∫ y in cellO a b (n0 + (k + 1)) j, (Rf a b f M ε y ^ d)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hFs k
  have h6 := mul_le_mul_of_nonneg_left hJ
    (by positivity : 0 ≤ ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * (CT.card : ℝ))
  linarith

/-- total number of evaluations under `Good` -/
theorem count {CT : Finset (Fin d → ℝ)} (hC : IsCover nm T CT) (nstar : ℕ) :
    ((allPts nm a b M ε A n0 T η CT nstar f).length : ℝ) ≤
      2 ^ (d * n0) * (1 + (A + 1) ^ d * CT.card) + 2 * η * Jint a b f M ε +
        ((1 + η) * (1 + 3 * η / 2) / (1 - η) / T) ^ d * CT.card * Jint a b f M ε := by
  have e : (allPts nm a b M ε A n0 T η CT nstar f).length =
      (phase1 nm a b M ε A n0 f).length + (phase2 nm a b M ε A n0 T η CT f).length := by
    simp [allPts, L12, phase3, if_pos (G.coverOK hC)]
  rw [e]; push_cast
  have h1 := G.phase1_real
  have h2 := G.phase2_real CT
  linarith

end Good

end C5

end CoveringDensity
