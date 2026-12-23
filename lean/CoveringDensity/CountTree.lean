import CoveringDensity.CountLeaves

/-! Count of evaluations, block 3: lengths of the lists and the tree count of Phase 1. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section C3
open scoped Classical

theorem length_flatMap_range {α : Type*} (g : ℕ → List α) (N : ℕ) :
    ((List.range N).flatMap g).length = ∑ k ∈ Finset.range N, (g k).length := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

theorem length_flatMap_toList {α β : Type*} (s : Finset β) (g : β → List α) :
    (s.toList.flatMap g).length = ∑ j ∈ s, (g j).length := by
  rw [List.length_flatMap]
  exact Finset.sum_map_toList s (fun j => (g j).length)

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε A η T τ τf r0 : ℝ} {n0 : ℕ}

theorem phase1_length :
    (phase1 nm a b M ε A n0 f).length =
      ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), (Act nm a b M ε A n0 f k).card := by
  unfold phase1
  rw [length_flatMap_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.length_map, Finset.length_toList]

theorem phase2_length (CT : Finset (Fin d → ℝ)) :
    (phase2 nm a b M ε A n0 T η CT f).length =
      ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), ∑ j ∈ leaves nm a b M ε A n0 f k,
        (∏ i, ⌈cside a b (n0 + k) i /
          (T * ((1 - η) * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k)))⌉₊) * CT.card := by
  unfold phase2
  rw [length_flatMap_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [length_flatMap_toList]
  exact Finset.sum_congr rfl fun j _ => leafPts_length _ _ _

theorem two_split_le (hd : 1 ≤ d) (k : ℕ) :
    2 * (splitC nm a b M ε A n0 f k).card ≤ (Act nm a b M ε A n0 f (k + 1)).card := by
  have h : ((splitC nm a b M ε A n0 f k) ×ˢ (Finset.range 2)).card ≤
      (Act nm a b M ε A n0 f (k + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => fun i => 2 * p.1 i + p.2) ?_ ?_
    · rintro ⟨j, e⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_range] at hp
      refine mem_Act_succ.2 ⟨j, hp.1, mem_children.2 fun i => ?_⟩
      show (2 * j i + e) / 2 = j i
      omega
    · rintro ⟨j, e⟩ hp ⟨j', e'⟩ hp' heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_range] at hp hp'
      have h0 := congrFun heq ⟨0, hd⟩
      simp only at h0
      have he : e = e' := by omega
      subst he
      have hj : j = j' := by
        ext i
        have := congrFun heq i
        simp only at this
        omega
      rw [hj]
  rw [Finset.card_product, Finset.card_range] at h
  omega

theorem card_Act (k : ℕ) : (Act nm a b M ε A n0 f k).card =
    (leaves nm a b M ε A n0 f k).card + (splitC nm a b M ε A n0 f k).card := by
  unfold leaves splitC
  exact (Finset.card_filter_add_card_filter_not _).symm

theorem tree_sum (hd : 1 ≤ d) (N : ℕ) :
    ∑ k ∈ Finset.range N, (Act nm a b M ε A n0 f (k + 1)).card + (Act nm a b M ε A n0 f 1).card ≤
      2 * ∑ k ∈ Finset.range N, (leaves nm a b M ε A n0 f (k + 1)).card +
        (Act nm a b M ε A n0 f (N + 1)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := card_Act (nm := nm) (a := a) (b := b) (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) (N + 1)
    have h2 := two_split_le (nm := nm) (a := a) (b := b) (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) hd (N + 1)
    omega

/-- Phase 1 uses at most 2^(d n0) + 2·#(leaves nm of level > n0) evaluations -/
theorem Good.phase1_count (G : Good nm a b f M K ε A η T τ τf r0 n0) :
    (phase1 nm a b M ε A n0 f).length ≤ 2 ^ (d * n0) +
      2 * ∑ k ∈ Finset.range (K1 nm a b M ε A n0 f), (leaves nm a b M ε A n0 f (k + 1)).card := by
  rw [phase1_length]
  have hK := Act_K1 (nm := nm) (n0 := n0) (f := f) G.hab G.hyp.hd G.hM G.hε G.hA0
  have hK' := Act_empty_succ hK
  have ht := tree_sum (nm := nm) (a := a) (b := b) (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) G.hyp.hd
    (K1 nm a b M ε A n0 f)
  rw [hK', Finset.card_empty] at ht
  have h1 := Finset.sum_range_succ (fun k => (Act nm a b M ε A n0 f k).card) (K1 nm a b M ε A n0 f)
  have h2 := Finset.sum_range_succ' (fun k => (Act nm a b M ε A n0 f k).card) (K1 nm a b M ε A n0 f)
  have h0 : (Act nm a b M ε A n0 f 0).card = 2 ^ (d * n0) := by rw [Act_zero, card_allCells]
  beta_reduce at h1 h2
  omega

end C3

end CoveringDensity
