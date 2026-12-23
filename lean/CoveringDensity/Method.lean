import CoveringDensity.Base

open MeasureTheory Set Filter Topology

namespace CoveringDensity


/-! ## Dyadic cells of D = Icc a b -/

section Cells

variable {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ)

/-- Δ = ‖b − a‖, the norm of the vector of the side lengths -/
def Del : ℝ := nm.N (b - a)

/-- h_n = 2^{-n} Δ/2 (half-diameter of a level-n cell in the norm) -/
noncomputable def hl (n : ℕ) : ℝ := Del nm a b / 2 / 2 ^ n

/-- side of a level-n cell in coordinate k -/
noncomputable def cside (n : ℕ) (k : Fin d) : ℝ := (b k - a k) / 2 ^ n

noncomputable def clo (n : ℕ) (j : Fin d → ℕ) : Fin d → ℝ := fun k => a k + j k * cside a b n k
noncomputable def chi (n : ℕ) (j : Fin d → ℕ) : Fin d → ℝ := fun k => a k + (j k + 1) * cside a b n k
noncomputable def ctr (n : ℕ) (j : Fin d → ℕ) : Fin d → ℝ :=
  fun k => a k + (j k + 1 / 2) * cside a b n k

/-- closed cell -/
def cell (n : ℕ) (j : Fin d → ℕ) : Set (Fin d → ℝ) := Icc (clo a b n j) (chi a b n j)
/-- half-open cell -/
def cellO (n : ℕ) (j : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun k => Ico (clo a b n j k) (chi a b n j k)

/-- valid indices at level n -/
def allCells (n : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range (2 ^ n)

/-- the 2^d children of a cell -/
def children (j : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Finset.image (fun e : Fin d → Fin 2 => fun k => 2 * j k + (e k : ℕ)) Finset.univ

/-- index of the level-n cell containing x (clipped at the upper faces) -/
noncomputable def idx (n : ℕ) (x : Fin d → ℝ) : Fin d → ℕ :=
  fun k => min ⌊(x k - a k) / cside a b n k⌋₊ (2 ^ n - 1)

variable {nm} {a b}

theorem cside_pos (hab : ∀ k, a k < b k) (n : ℕ) (k : Fin d) : 0 < cside a b n k :=
  div_pos (sub_pos.2 (hab k)) (by positivity)

theorem cside_succ (n : ℕ) (k : Fin d) : cside a b (n + 1) k = cside a b n k / 2 := by
  unfold cside; rw [pow_succ]; field_simp

theorem mem_allCells {n : ℕ} {j : Fin d → ℕ} : j ∈ allCells n ↔ ∀ k, j k < 2 ^ n := by
  simp [allCells, Fintype.mem_piFinset]

theorem card_allCells (n : ℕ) : (allCells (d := d) n).card = 2 ^ (d * n) := by
  simp only [allCells, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

theorem card_children_le (j : Fin d → ℕ) : (children j).card ≤ 2 ^ d := by
  unfold children
  refine Finset.card_image_le.trans ?_
  simp

theorem mem_children {j j' : Fin d → ℕ} : j' ∈ children j ↔ ∀ k, j' k / 2 = j k := by
  unfold children
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩ k
    have := (e k).isLt
    show (2 * j k + (e k : ℕ)) / 2 = j k
    omega
  · intro h
    refine ⟨fun k => ⟨j' k % 2, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    ext k; simp only
    have := h k; omega

theorem children_valid {n : ℕ} {j j' : Fin d → ℕ} (hj : j ∈ allCells n) (hj' : j' ∈ children j) :
    j' ∈ allCells (n + 1) := by
  rw [mem_allCells] at hj ⊢
  intro k
  have h1 := (mem_children.1 hj') k
  have h2 := hj k
  rw [pow_succ]; omega

theorem parent_unique {j1 j2 j' : Fin d → ℕ} (h1 : j' ∈ children j1) (h2 : j' ∈ children j2) :
    j1 = j2 := by
  ext k; rw [← (mem_children.1 h1) k, ← (mem_children.1 h2) k]

theorem cell_subset (hab : ∀ k, a k < b k) {n : ℕ} {j : Fin d → ℕ} (hj : j ∈ allCells n) :
    cell a b n j ⊆ Icc a b := by
  intro x hx
  rw [mem_allCells] at hj
  constructor
  · intro k
    have h1 := hx.1 k
    simp only [clo] at h1
    have : 0 ≤ (j k : ℝ) * cside a b n k := mul_nonneg (by positivity) (cside_pos hab n k).le
    linarith
  · intro k
    have h1 := hx.2 k
    simp only [chi] at h1
    have hjk : ((j k : ℝ) + 1) ≤ 2 ^ n := by
      have := hj k; exact_mod_cast this
    have : ((j k : ℝ) + 1) * cside a b n k ≤ 2 ^ n * cside a b n k :=
      mul_le_mul_of_nonneg_right hjk (cside_pos hab n k).le
    have e : (2 : ℝ) ^ n * cside a b n k = b k - a k := by unfold cside; field_simp
    linarith

theorem cellO_subset_cell (n : ℕ) (j : Fin d → ℕ) : cellO a b n j ⊆ cell a b n j := by
  intro x hx
  simp only [cellO, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx
  exact ⟨fun k => (hx k).1, fun k => (hx k).2.le⟩

theorem measurableSet_cellO (n : ℕ) (j : Fin d → ℕ) : MeasurableSet (cellO a b n j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cellO (hab : ∀ k, a k < b k) (n : ℕ) (j : Fin d → ℕ) :
    (volume (cellO a b n j)).toReal = ∏ k, cside a b n k := by
  unfold cellO
  rw [Real.volume_pi_Ico_toReal]
  · congr 1; ext k; simp only [chi, clo]; ring
  · intro k; simp only [chi, clo]
    nlinarith [cside_pos hab n k]

theorem prod_cside (n : ℕ) : ∏ k, cside a b n k = (∏ k, (b k - a k)) / 2 ^ (d * n) := by
  unfold cside
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm n d]

theorem idx_valid (n : ℕ) (x : Fin d → ℝ) : idx a b n x ∈ allCells n := by
  rw [mem_allCells]; intro k
  have : 0 < 2 ^ n := by positivity
  simp only [idx]; omega

theorem mem_cell_idx (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) (n : ℕ) :
    x ∈ cell a b n (idx a b n x) := by
  have hc := cside_pos hab n
  constructor
  · intro k
    simp only [clo, idx]
    have h0 : 0 ≤ (x k - a k) / cside a b n k := div_nonneg (by linarith [hx.1 k]) (hc k).le
    have h1 : ((min ⌊(x k - a k) / cside a b n k⌋₊ (2 ^ n - 1) : ℕ) : ℝ) ≤ (x k - a k) / cside a b n k :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le h0)
    rw [le_div_iff₀ (hc k)] at h1
    linarith
  · intro k
    simp only [chi, idx]
    have h0 : 0 ≤ (x k - a k) / cside a b n k := div_nonneg (by linarith [hx.1 k]) (hc k).le
    by_cases hm : ⌊(x k - a k) / cside a b n k⌋₊ ≤ 2 ^ n - 1
    · rw [min_eq_left hm]
      have h2 := Nat.lt_floor_add_one ((x k - a k) / cside a b n k)
      rw [div_lt_iff₀ (hc k)] at h2
      linarith
    · push Not at hm
      rw [min_eq_right hm.le]
      have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have e : (((2 ^ n - 1 : ℕ) : ℝ) + 1) = 2 ^ n := by
        rw [Nat.cast_sub hp]; push_cast; ring
      rw [e]
      have e2 : (2 : ℝ) ^ n * cside a b n k = b k - a k := by unfold cside; field_simp
      linarith [hx.2 k]

theorem idx_succ (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) (n : ℕ) :
    idx a b (n + 1) x ∈ children (idx a b n x) := by
  rw [mem_children]; intro k
  simp only [idx]
  set y := (x k - a k) / cside a b n k
  have hy0 : 0 ≤ y := div_nonneg (by linarith [hx.1 k]) (cside_pos hab n k).le
  have hy : (x k - a k) / cside a b (n + 1) k = 2 * y := by
    rw [cside_succ]; simp only [y]; field_simp
  rw [hy]
  have hfl : ⌊2 * y⌋₊ / 2 = ⌊y⌋₊ := by
    have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
    have h3 : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith
    have h4 : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; linarith
    omega
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem idx_of_mem_cellO (hab : ∀ k, a k < b k) {n : ℕ} {j : Fin d → ℕ} (hj : j ∈ allCells n)
    {x : Fin d → ℝ} (hx : x ∈ cellO a b n j) : idx a b n x = j := by
  rw [mem_allCells] at hj
  simp only [cellO, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hx
  ext k
  have hc := cside_pos hab n k
  have h1 := (hx k).1; have h2 := (hx k).2
  simp only [clo, chi] at h1 h2
  have hfl : ⌊(x k - a k) / cside a b n k⌋₊ = j k := by
    rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [show (0:ℝ) ≤ j k from by positivity]) hc.le)]
    constructor
    · rw [le_div_iff₀ hc]; linarith
    · rw [div_lt_iff₀ hc]; linarith
  simp only [idx, hfl]
  have := hj k; omega

theorem ndist_ctr_le {n : ℕ} {j : Fin d → ℕ} (hab : ∀ k, a k < b k) {x : Fin d → ℝ}
    (hx : x ∈ cell a b n j) : ndist nm x (ctr a b n j) ≤ hl nm a b n := by
  have e : hl nm a b n = nm.N ((1 / 2 / 2 ^ n : ℝ) • (b - a)) := by
    unfold hl Del; rw [nm.smul', abs_of_pos (by positivity)]; ring
  rw [e]
  refine ndist_le_of_abs_le nm fun k => ?_
  have h1 := hx.1 k; have h2 := hx.2 k
  simp only [clo, chi] at h1 h2
  simp only [ctr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hc := cside_pos hab n k
  have e2 : 1 / 2 / 2 ^ n * (b k - a k) = cside a b n k / 2 := by unfold cside; ring
  rw [e2, abs_of_pos (by positivity : (0 : ℝ) < cside a b n k / 2), abs_le]; constructor <;> linarith

theorem ctr_mem_cell (hab : ∀ k, a k < b k) (n : ℕ) (j : Fin d → ℕ) : ctr a b n j ∈ cell a b n j := by
  constructor <;> intro k <;> simp only [ctr, clo, chi] <;> nlinarith [cside_pos hab n k]

theorem child_cell_subset (hab : ∀ k, a k < b k) {n : ℕ} {j j' : Fin d → ℕ} (h : j' ∈ children j) :
    cell a b (n + 1) j' ⊆ cell a b n j := by
  have hj := mem_children.1 h
  intro x hx
  have hk : ∀ k, (j' k : ℝ) = 2 * j k + (j' k % 2 : ℕ) := by
    intro k; have := hj k; exact_mod_cast (by omega : j' k = 2 * j k + j' k % 2)
  constructor
  · intro k
    have h1 := hx.1 k; simp only [clo] at h1 ⊢
    rw [cside_succ, hk k] at h1
    have : ((j' k % 2 : ℕ) : ℝ) ≥ 0 := by positivity
    nlinarith [cside_pos hab n k]
  · intro k
    have h1 := hx.2 k; simp only [chi] at h1 ⊢
    rw [cside_succ, hk k] at h1
    have : ((j' k % 2 : ℕ) : ℝ) ≤ 1 := by
      have : j' k % 2 ≤ 1 := by omega
      exact_mod_cast this
    nlinarith [cside_pos hab n k]

theorem ndist_ctr_child (hab : ∀ k, a k < b k) {n : ℕ} {j j' : Fin d → ℕ} (h : j' ∈ children j) :
    ndist nm (ctr a b (n + 1) j') (ctr a b n j) = hl nm a b (n + 1) := by
  have hj := mem_children.1 h
  have e : hl nm a b (n + 1) = nm.N ((1 / 2 / 2 ^ (n + 1) : ℝ) • (b - a)) := by
    unfold hl Del; rw [nm.smul', abs_of_pos (by positivity)]; ring
  rw [e]; unfold ndist
  refine nm.congr_abs fun k => ?_
  have hk : (j' k : ℝ) = 2 * j k + (j' k % 2 : ℕ) := by
    have := hj k; exact_mod_cast (by omega : j' k = 2 * j k + j' k % 2)
  simp only [ctr, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [cside_succ, hk]
  have hc := cside_pos hab n k
  have e2 : 1 / 2 / 2 ^ (n + 1) * (b k - a k) = cside a b n k / 4 := by
    unfold cside; rw [pow_succ]; ring
  rw [e2, abs_of_pos (by positivity : (0 : ℝ) < cside a b n k / 4)]
  rcases Nat.mod_two_eq_zero_or_one (j' k) with h0 | h0 <;> rw [h0] <;> push_cast
  · rw [show a k + (2 * j k + 0 + 1 / 2) * (cside a b n k / 2) - (a k + (j k + 1 / 2) * cside a b n k)
      = -(cside a b n k / 4) by ring, abs_neg, abs_of_pos (by positivity)]
  · rw [show a k + (2 * j k + 1 + 1 / 2) * (cside a b n k / 2) - (a k + (j k + 1 / 2) * cside a b n k)
      = cside a b n k / 4 by ring, abs_of_pos (by positivity)]

theorem cellO_disjoint (hab : ∀ k, a k < b k) {n : ℕ} {j j' : Fin d → ℕ} (hj : j ∈ allCells n)
    (hj' : j' ∈ allCells n) (hne : j ≠ j') : Disjoint (cellO a b n j) (cellO a b n j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hne ((idx_of_mem_cellO hab hj hx).symm.trans (idx_of_mem_cellO hab hj' hx'))

theorem hl_succ (n : ℕ) : hl nm a b (n + 1) = hl nm a b n / 2 := by
  unfold hl; rw [pow_succ]; field_simp

theorem hl_pos (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (n : ℕ) : 0 < hl nm a b n := by
  unfold hl Del
  have : 0 < nm.N (b - a) :=
    lt_of_lt_of_le (abs_pos.2 (sub_pos.2 (hab ⟨0, hd⟩)).ne') (nm.abs_le' (b - a) ⟨0, hd⟩)
  positivity

theorem hl_anti (n n' : ℕ) (h : n ≤ n') (hab : ∀ k, a k < b k) (hd : 1 ≤ d) :
    hl nm a b n' ≤ hl nm a b n := by
  have hD : 0 < Del nm a b / 2 := by have := hl_pos (nm := nm) hab hd 0; simpa [hl] using this
  unfold hl
  exact div_le_div_of_nonneg_left hD.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem cside_le_hl (n : ℕ) (k : Fin d) (_hab : ∀ k, a k < b k) : cside a b n k ≤ 2 * hl nm a b n := by
  unfold cside hl Del
  have : b k - a k ≤ nm.N (b - a) := (le_abs_self _).trans (nm.abs_le' (b - a) k)
  rw [show 2 * (nm.N (b - a) / 2 / 2 ^ n) = nm.N (b - a) / 2 ^ n by ring]
  exact div_le_div_of_nonneg_right this (by positivity)

end Cells


/-! ## The method: Phase 1 (dyadic refinement) -/

section Phase1

open scoped Classical

variable {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε A : ℝ) (n0 : ℕ) (f : (Fin d → ℝ) → ℝ)

/-- ρ_Q = (f(c) − β + ε)/M -/
noncomputable def rho (n : ℕ) (j : Fin d → ℕ) (β : ℝ) : ℝ := (f (ctr a b n j) - β + ε) / M

/-- Phase 1 state at level n0+k: (active cells, best value after evaluating their centres) -/
noncomputable def P1 : ℕ → Finset (Fin d → ℕ) × ℝ
  | 0 => (allCells n0, (allCells n0).fold min (f (ctr a b n0 0)) (fun j => f (ctr a b n0 j)))
  | k + 1 =>
    let p := P1 k
    let sp := p.1.filter (fun j => ¬ hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j p.2)
    let act := sp.biUnion children
    (act, act.fold min p.2 (fun j => f (ctr a b (n0 + k + 1) j)))

noncomputable def Act (k : ℕ) : Finset (Fin d → ℕ) := (P1 nm a b M ε A n0 f k).1
noncomputable def bet (k : ℕ) : ℝ := (P1 nm a b M ε A n0 f k).2
noncomputable def splitC (k : ℕ) : Finset (Fin d → ℕ) :=
  (Act nm a b M ε A n0 f k).filter
    (fun j => ¬ hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))
noncomputable def leaves (k : ℕ) : Finset (Fin d → ℕ) :=
  (Act nm a b M ε A n0 f k).filter
    (fun j => hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))

/-- number of Phase-1 levels -/
noncomputable def K1 : ℕ := sInf {k | Act nm a b M ε A n0 f k = ∅}

variable {nm} {a b M ε A n0 f}

theorem Act_zero : Act nm a b M ε A n0 f 0 = allCells n0 := rfl

theorem Act_succ (k : ℕ) : Act nm a b M ε A n0 f (k + 1) = (splitC nm a b M ε A n0 f k).biUnion children := rfl

theorem bet_zero : bet nm a b M ε A n0 f 0 =
    (allCells n0).fold min (f (ctr a b n0 0)) (fun j => f (ctr a b n0 j)) := rfl

theorem bet_succ (k : ℕ) : bet nm a b M ε A n0 f (k + 1) =
    (Act nm a b M ε A n0 f (k + 1)).fold min (bet nm a b M ε A n0 f k)
      (fun j => f (ctr a b (n0 + k + 1) j)) := rfl

theorem mem_Act_succ {k : ℕ} {j' : Fin d → ℕ} :
    j' ∈ Act nm a b M ε A n0 f (k + 1) ↔ ∃ j ∈ splitC nm a b M ε A n0 f k, j' ∈ children j := by
  rw [Act_succ, Finset.mem_biUnion]

theorem splitC_subset (k : ℕ) : splitC nm a b M ε A n0 f k ⊆ Act nm a b M ε A n0 f k :=
  Finset.filter_subset _ _

theorem leaves_subset (k : ℕ) : leaves nm a b M ε A n0 f k ⊆ Act nm a b M ε A n0 f k :=
  Finset.filter_subset _ _

theorem mem_leaves {k : ℕ} {j : Fin d → ℕ} : j ∈ leaves nm a b M ε A n0 f k ↔
    j ∈ Act nm a b M ε A n0 f k ∧ hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) :=
  Finset.mem_filter

theorem mem_splitC {k : ℕ} {j : Fin d → ℕ} : j ∈ splitC nm a b M ε A n0 f k ↔
    j ∈ Act nm a b M ε A n0 f k ∧ ¬ hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) :=
  Finset.mem_filter

theorem leaf_or_split {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ Act nm a b M ε A n0 f k) :
    j ∈ leaves nm a b M ε A n0 f k ∨ j ∈ splitC nm a b M ε A n0 f k := by
  by_cases h : hl nm a b (n0 + k) ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k)
  · exact Or.inl (mem_leaves.2 ⟨hj, h⟩)
  · exact Or.inr (mem_splitC.2 ⟨hj, h⟩)

theorem not_leaf_of_split {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ splitC nm a b M ε A n0 f k) :
    j ∉ leaves nm a b M ε A n0 f k := fun h => (mem_splitC.1 hj).2 (mem_leaves.1 h).2

theorem bet_le_ctr {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ Act nm a b M ε A n0 f k) :
    bet nm a b M ε A n0 f k ≤ f (ctr a b (n0 + k) j) := by
  cases k with
  | zero => rw [bet_zero, Finset.fold_min_le]; exact Or.inr ⟨j, hj, le_rfl⟩
  | succ k => rw [bet_succ, Finset.fold_min_le]; exact Or.inr ⟨j, hj, le_rfl⟩

theorem bet_succ_le (k : ℕ) : bet nm a b M ε A n0 f (k + 1) ≤ bet nm a b M ε A n0 f k := by
  rw [bet_succ, Finset.fold_min_le]; exact Or.inl le_rfl

theorem bet_anti {k k' : ℕ} (h : k ≤ k') : bet nm a b M ε A n0 f k' ≤ bet nm a b M ε A n0 f k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (bet_succ_le _).trans ih

theorem Act_valid (_hab : ∀ k, a k < b k) (k : ℕ) : Act nm a b M ε A n0 f k ⊆ allCells (n0 + k) := by
  induction k with
  | zero => exact fun j hj => hj
  | succ k ih =>
    intro j' hj'
    obtain ⟨j, hj, hjj'⟩ := mem_Act_succ.1 hj'
    exact children_valid (ih (splitC_subset k hj)) hjj'

/-- every evaluated value is ≥ m -/
theorem bet_ge (hab : ∀ k, a k < b k) {m : ℝ} (hm : ∀ x ∈ Icc a b, m ≤ f x) (k : ℕ) :
    m ≤ bet nm a b M ε A n0 f k := by
  induction k with
  | zero =>
    rw [bet_zero, Finset.le_fold_min]
    refine ⟨hm _ (cell_subset hab (by rw [mem_allCells]; intro k; simp) (ctr_mem_cell hab _ _)),
      fun j hj => hm _ (cell_subset hab hj (ctr_mem_cell hab _ _))⟩
  | succ k ih =>
    rw [bet_succ, Finset.le_fold_min]
    exact ⟨ih, fun j hj => hm _ (cell_subset hab (Act_valid hab (k + 1) hj) (ctr_mem_cell hab _ _))⟩

theorem Act_empty_succ {k : ℕ} (h : Act nm a b M ε A n0 f k = ∅) : Act nm a b M ε A n0 f (k + 1) = ∅ := by
  rw [Act_succ, splitC, h]; simp

theorem Act_empty_of_le {k k' : ℕ} (hk : k ≤ k') (h : Act nm a b M ε A n0 f k = ∅) :
    Act nm a b M ε A n0 f k' = ∅ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact Act_empty_succ ih

/-- Phase 1 terminates (for every f) -/
theorem exists_Act_empty (_hab : ∀ k, a k < b k) (_hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    ∃ k, Act nm a b M ε A n0 f k = ∅ := by
  have hpos : 0 < A * ε / M := by positivity
  have hlim : Tendsto (fun k : ℕ => hl nm a b (n0 + k)) atTop (𝓝 0) := by
    unfold hl
    have : Tendsto (fun k : ℕ => Del nm a b / 2 * ((1 / 2) ^ n0 * (1 / 2) ^ k)) atTop
        (𝓝 (Del nm a b / 2 * ((1 / 2) ^ n0 * 0))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _ |>.const_mul _
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    rw [pow_add, one_div_pow, one_div_pow]; field_simp
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨k + 1, ?_⟩
  rw [Act_succ]
  have : splitC nm a b M ε A n0 f k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hjA, hnot⟩ := mem_splitC.1 hj
    apply hnot
    have h1 := bet_le_ctr hjA
    have h2 : ε / M ≤ rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) := by
      unfold rho; exact div_le_div_of_nonneg_right (by linarith) hM.le
    calc hl nm a b (n0 + k) ≤ A * ε / M := hk.le
      _ = A * (ε / M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hA.le
  rw [this]; rfl

theorem Act_K1 (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    Act nm a b M ε A n0 f (K1 nm a b M ε A n0 f) = ∅ :=
  Nat.sInf_mem (exists_Act_empty hab hd hM hε hA)

theorem Act_ne_of_lt_K1 {k : ℕ} (hk : k < K1 nm a b M ε A n0 f) : Act nm a b M ε A n0 f k ≠ ∅ :=
  fun h => absurd (Nat.sInf_le h) (not_le.2 hk)

/-! ### the chain of cells containing a point -/

theorem chain_act (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) (k : ℕ)
    (h : ∀ i < k, idx a b (n0 + i) x ∈ splitC nm a b M ε A n0 f i) :
    idx a b (n0 + k) x ∈ Act nm a b M ε A n0 f k := by
  induction k with
  | zero => exact idx_valid _ _
  | succ k ih =>
    rw [mem_Act_succ]
    exact ⟨_, h k (Nat.lt_succ_self k), idx_succ hab hx (n0 + k)⟩

theorem chain_split (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) {k : ℕ}
    (h : idx a b (n0 + (k + 1)) x ∈ Act nm a b M ε A n0 f (k + 1)) :
    idx a b (n0 + k) x ∈ splitC nm a b M ε A n0 f k := by
  obtain ⟨j, hj, hjj⟩ := mem_Act_succ.1 h
  rwa [parent_unique (idx_succ hab hx (n0 + k)) hjj]

theorem chain_split_of_lt (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) {k k' : ℕ}
    (hkk : k < k') (h : idx a b (n0 + k') x ∈ Act nm a b M ε A n0 f k') :
    idx a b (n0 + k) x ∈ splitC nm a b M ε A n0 f k := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    have hs := chain_split hab hx h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkk with hlt | heq
    · exact ih hlt (splitC_subset _ hs)
    · rw [heq]; exact hs

/-- every point of D lies in a (closed) leaf -/
theorem exists_leaf (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) {K : ℕ}
    (hK : Act nm a b M ε A n0 f K = ∅) :
    ∃ k < K, idx a b (n0 + k) x ∈ leaves nm a b M ε A n0 f k := by
  by_contra hne
  push Not at hne
  have : ∀ k ≤ K, (∀ i < k, idx a b (n0 + i) x ∈ splitC nm a b M ε A n0 f i) := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact ih' i hlt
      · have hact := chain_act hab hx i ih'
        rcases leaf_or_split hact with hl | hs
        · exact absurd hl (hne i (by omega))
        · exact hs
  have := chain_act hab hx K (this K le_rfl)
  rw [hK] at this; simp at this

/-- half-open leaves nm are pairwise disjoint -/
theorem leaf_unique (hab : ∀ k, a k < b k) {x : Fin d → ℝ} {k k' : ℕ} {j j' : Fin d → ℕ}
    (hj : j ∈ leaves nm a b M ε A n0 f k) (hj' : j' ∈ leaves nm a b M ε A n0 f k')
    (hx : x ∈ cellO a b (n0 + k) j) (hx' : x ∈ cellO a b (n0 + k') j') : k = k' ∧ j = j' := by
  have hjv := Act_valid hab k (leaves_subset k hj)
  have hjv' := Act_valid hab k' (leaves_subset k' hj')
  have hxD : x ∈ Icc a b := cell_subset hab hjv (cellO_subset_cell _ _ hx)
  have e1 := idx_of_mem_cellO hab hjv hx
  have e2 := idx_of_mem_cellO hab hjv' hx'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exfalso
    have hs := chain_split_of_lt hab hxD hlt (e2 ▸ leaves_subset k' hj')
    rw [e1] at hs; exact not_leaf_of_split hs hj
  · subst heq; exact ⟨rfl, e1.symm.trans e2⟩
  · exfalso
    have hs := chain_split_of_lt hab hxD hgt (e1 ▸ leaves_subset k hj)
    rw [e2] at hs; exact not_leaf_of_split hs hj'

end Phase1

/-! ## Phases 2 and 3, the evaluated points and the output -/

section Phase23

open scoped Classical

variable {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε A : ℝ) (n0 : ℕ) (T η : ℝ) (CT : Finset (Fin d → ℝ))
  (nstar : ℕ) (f : (Fin d → ℝ) → ℝ)

/-- coordinatewise projection onto the box [lo, hi]; it does not increase the distance to the
points of the box, because the norm is monotone in the absolute values of the coordinates -/
def clampv (lo hi x : Fin d → ℝ) : Fin d → ℝ := fun k => max (lo k) (min (hi k) (x k))

/-- Phase 2 points of the leaf (n, j) with radius r = (1−η)ρ: ∏⌈side_k/(Tr)⌉ cubes of side Tr,
each covered by the balls of radius r centred at r·CT (CT = optimal cover of [0,T]^d), projected onto the cell -/
noncomputable def leafPts (n : ℕ) (j : Fin d → ℕ) (ρ : ℝ) : List (Fin d → ℝ) :=
  ((Fintype.piFinset (fun k => Finset.range ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊)) ×ˢ CT).toList.map
    (fun p => clampv (clo a b n j) (chi a b n j)
      (fun k => clo a b n j k + T * ((1 - η) * ρ) * p.1 k + (1 - η) * ρ * p.2 k))

noncomputable def phase1 : List (Fin d → ℝ) :=
  (List.range (K1 nm a b M ε A n0 f)).flatMap
    (fun k => (Act nm a b M ε A n0 f k).toList.map (ctr a b (n0 + k)))

noncomputable def phase2 : List (Fin d → ℝ) :=
  (List.range (K1 nm a b M ε A n0 f)).flatMap (fun k => (leaves nm a b M ε A n0 f k).toList.flatMap
    (fun j => leafPts a b T η CT (n0 + k) j (rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))))

noncomputable def L12 : List (Fin d → ℝ) := phase1 nm a b M ε A n0 f ++ phase2 nm a b M ε A n0 T η CT f

/-- best value after Phases 1–2 -/
noncomputable def beta12 : ℝ := sInf (f '' {p | p ∈ L12 nm a b M ε A n0 T η CT f})

/-- Phase 3 test: do the balls {x : M ndist(x,s) ≤ f(s) − β + ε} cover D? -/
def coverOK : Prop := ∀ x ∈ Icc a b, ∃ p ∈ L12 nm a b M ε A n0 T η CT f,
  M * ndist nm x p ≤ f p - beta12 nm a b M ε A n0 T η CT f + ε

noncomputable def phase3 : List (Fin d → ℝ) :=
  if coverOK nm a b M ε A n0 T η CT f then [] else (allCells nstar).toList.map (ctr a b nstar)

/-- all evaluated points, in order -/
noncomputable def allPts : List (Fin d → ℝ) :=
  L12 nm a b M ε A n0 T η CT f ++ phase3 nm a b M ε A n0 T η CT nstar f

/-- the returned point: the best evaluated point -/
noncomputable def xhat : Fin d → ℝ := ((allPts nm a b M ε A n0 T η CT nstar f).argmin f).getD a

variable {nm} {a b M ε A n0 T η CT nstar f}

theorem leafPts_length (n : ℕ) (j : Fin d → ℕ) (ρ : ℝ) :
    (leafPts a b T η CT n j ρ).length =
      (∏ k, ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊) * CT.card := by
  simp [leafPts, Finset.length_toList, Finset.card_product, Fintype.card_piFinset]

theorem clampv_mem {lo hi : Fin d → ℝ} (h : lo ≤ hi) (x : Fin d → ℝ) : clampv lo hi x ∈ Icc lo hi :=
  ⟨fun _k => le_max_left _ _, fun k => max_le (h k) (min_le_left _ _)⟩

theorem abs_clampv_le {lo hi x z : Fin d → ℝ} (hz : z ∈ Icc lo hi) (k : Fin d) :
    |z k - clampv lo hi x k| ≤ |z k - x k| := by
  have h1 := hz.1 k; have h2 := hz.2 k
  simp only [clampv]
  rcases le_total (hi k) (x k) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h]
    rcases le_total (lo k) (x k) with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem ndist_clampv_le {lo hi x z : Fin d → ℝ} (hz : z ∈ Icc lo hi) :
    ndist nm z (clampv lo hi x) ≤ ndist nm z x :=
  ndist_mono nm fun k => abs_clampv_le hz k

theorem clo_le_chi (hab : ∀ k, a k < b k) (n : ℕ) (j : Fin d → ℕ) : clo a b n j ≤ chi a b n j := by
  intro k; simp only [clo, chi]; nlinarith [cside_pos hab n k]

theorem K1_pos (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    0 < K1 nm a b M ε A n0 f := by
  by_contra h
  push Not at h
  have h0 : K1 nm a b M ε A n0 f = 0 := by omega
  have := Act_K1 (nm := nm) (n0 := n0) (f := f) hab hd hM hε hA
  rw [h0, Act_zero] at this
  have hne : (allCells (d := d) n0).Nonempty := ⟨fun _ => 0, by rw [mem_allCells]; intro k; positivity⟩
  rw [this] at hne; simp at hne

theorem mem_phase1 {p : Fin d → ℝ} : p ∈ phase1 nm a b M ε A n0 f ↔
    ∃ k < K1 nm a b M ε A n0 f, ∃ j ∈ Act nm a b M ε A n0 f k, p = ctr a b (n0 + k) j := by
  simp only [phase1, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨k, hk, j, hj, rfl⟩; exact ⟨k, hk, j, hj, rfl⟩
  · rintro ⟨k, hk, j, hj, rfl⟩; exact ⟨k, hk, j, hj, rfl⟩

theorem mem_phase2 {p : Fin d → ℝ} : p ∈ phase2 nm a b M ε A n0 T η CT f ↔
    ∃ k < K1 nm a b M ε A n0 f, ∃ j ∈ leaves nm a b M ε A n0 f k,
      p ∈ leafPts a b T η CT (n0 + k) j (rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k)) := by
  simp only [phase2, List.mem_flatMap, List.mem_range, Finset.mem_toList]

theorem leafPts_subset (hab : ∀ k, a k < b k) {n : ℕ} {j : Fin d → ℕ} (hj : j ∈ allCells n) (ρ : ℝ)
    {p : Fin d → ℝ} (hp : p ∈ leafPts a b T η CT n j ρ) : p ∈ Icc a b := by
  simp only [leafPts, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact cell_subset hab hj (clampv_mem (clo_le_chi hab n j) _)

theorem allPts_subset (hab : ∀ k, a k < b k) {p : Fin d → ℝ}
    (hp : p ∈ allPts nm a b M ε A n0 T η CT nstar f) : p ∈ Icc a b := by
  simp only [allPts, L12, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨k, -, j, hj, rfl⟩ := mem_phase1.1 hp
    exact cell_subset hab (Act_valid hab k hj) (ctr_mem_cell hab _ _)
  · obtain ⟨k, -, j, hj, hp⟩ := mem_phase2.1 hp
    exact leafPts_subset hab (Act_valid hab k (leaves_subset k hj)) _ hp
  · unfold phase3 at hp
    split_ifs at hp
    · simp at hp
    · simp only [List.mem_map, Finset.mem_toList] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact cell_subset hab hj (ctr_mem_cell hab _ _)

theorem allPts_ne_nil (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    allPts nm a b M ε A n0 T η CT nstar f ≠ [] := by
  have hK := K1_pos (nm := nm) (n0 := n0) (f := f) hab hd hM hε hA
  have hmem : ctr a b (n0 + 0) (fun _ => 0) ∈ phase1 nm a b M ε A n0 f :=
    mem_phase1.2 ⟨0, hK, fun _ => 0, by rw [Act_zero, mem_allCells]; intro k; positivity, rfl⟩
  intro h
  have : ctr a b (n0 + 0) (fun _ => 0) ∈ allPts nm a b M ε A n0 T η CT nstar f := by
    simp only [allPts, L12, List.mem_append]; exact Or.inl (Or.inl hmem)
  rw [h] at this; simp at this

theorem xhat_spec (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    xhat nm a b M ε A n0 T η CT nstar f ∈ allPts nm a b M ε A n0 T η CT nstar f ∧
      ∀ p ∈ allPts nm a b M ε A n0 T η CT nstar f, f (xhat nm a b M ε A n0 T η CT nstar f) ≤ f p := by
  have hne := allPts_ne_nil (nm := nm) (n0 := n0) (T := T) (η := η) (CT := CT) (nstar := nstar) (f := f)
    hab hd hM hε hA
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (fun h : List.argmin f (allPts nm a b M ε A n0 T η CT nstar f) = none => hne (List.argmin_eq_none.1 h))
  have hx : xhat nm a b M ε A n0 T η CT nstar f = m := by simp [xhat, hm]
  rw [hx]
  exact ⟨List.argmin_mem hm, fun p hp => List.le_of_mem_argmin hp hm⟩

/-- the final covering property: the balls {M ndist(x,s) ≤ f(s) − f(x̂) + ε} cover D -/
theorem final_cover (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (hnstar : hl nm a b nstar ≤ ε / M) :
    ∀ x ∈ Icc a b, ∃ p ∈ allPts nm a b M ε A n0 T η CT nstar f,
      M * ndist nm x p ≤ f p - f (xhat nm a b M ε A n0 T η CT nstar f) + ε := by
  intro x hx
  obtain ⟨hxm, hxmin⟩ := xhat_spec (n0 := n0) (T := T) (η := η) (CT := CT) (nstar := nstar) (f := f)
    hab hd hM hε hA
  by_cases hc : coverOK nm a b M ε A n0 T η CT f
  · obtain ⟨p, hp, hpx⟩ := hc x hx
    have hp' : p ∈ allPts nm a b M ε A n0 T η CT nstar f := by
      simp only [allPts, List.mem_append]; exact Or.inl hp
    refine ⟨p, hp', hpx.trans ?_⟩
    have : f (xhat nm a b M ε A n0 T η CT nstar f) ≤ beta12 nm a b M ε A n0 T η CT f := by
      refine le_csInf ⟨f p, mem_image_of_mem f hp⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hxmin q (by simp only [allPts, List.mem_append]; exact Or.inl hq)
    linarith
  · set j := idx a b nstar x
    have hjv : j ∈ allCells nstar := idx_valid _ _
    have hmem : ctr a b nstar j ∈ allPts nm a b M ε A n0 T η CT nstar f := by
      simp only [allPts, phase3, if_neg hc, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inr ⟨j, hjv, rfl⟩
    refine ⟨_, hmem, ?_⟩
    have h1 := ndist_ctr_le (nm := nm) hab (mem_cell_idx hab hx nstar)
    have h2 : M * ndist nm x (ctr a b nstar j) ≤ ε := by
      calc M * ndist nm x (ctr a b nstar j) ≤ M * (ε / M) :=
            mul_le_mul_of_nonneg_left (h1.trans hnstar) hM.le
        _ = ε := by field_simp
    linarith [hxmin _ hmem]

end Phase23

end CoveringDensity
