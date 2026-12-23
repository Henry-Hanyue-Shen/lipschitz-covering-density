import CoveringDensity.CountCells

/-! Count of evaluations, the leaves nm and the Phase 3 test. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section C2
open scoped Classical

variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε A η T τ τf r0 : ℝ} {n0 : ℕ}

namespace Good

variable (G : Good nm a b f M K ε A η T τ τf r0 n0)
include G

/-- a leaf of level > n0: f varies by ≤ ηMρ on it, ρ ≤ (5/2)h/A, and R ≤ (1+3η/2)ρ on it -/
theorem leaf_succ {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f (k + 1)) :
    (∀ x ∈ cell a b (n0 + (k + 1)) j, |f x - f (ctr a b (n0 + (k + 1)) j)| ≤
        η * M * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))) ∧
    rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) ≤ 5 / 2 * (hl nm a b (n0 + (k + 1)) / A) ∧
    (∀ x ∈ cell a b (n0 + (k + 1)) j, Rf a b f M ε x ≤
        (1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))) := by
  obtain ⟨hjA, hle⟩ := mem_leaves.1 hj
  obtain ⟨j0, hj0, hch⟩ := mem_Act_succ.1 hjA
  obtain ⟨hsl, hR⟩ := G.child_facts hj0 hch
  have hM := G.hM
  have hA0 := G.hA0
  have hη0 := G.hη0
  have h1 : hl nm a b (n0 + (k + 1)) / A ≤ rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) := by
    rw [div_le_iff₀ hA0, mul_comm]; exact hle
  have h2 := G.eps_le_rho hjA
  have h3 := G.R_le_rho (k := k + 1) (j := j)
  have h4 := G.rho_le_R (k := k + 1) (j := j)
  have hsl' : ∀ x ∈ cell a b (n0 + (k + 1)) j, |f x - f (ctr a b (n0 + (k + 1)) j)| ≤
        η * M * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) := by
    intro x hx
    exact (hsl x hx).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine ⟨hsl', h4.trans hR, ?_⟩
  intro x hx
  have h5 := (abs_le.1 (hsl' x hx)).2
  have e : Rf a b f M ε x = Rf a b f M ε (ctr a b (n0 + (k + 1)) j) +
      (f x - f (ctr a b (n0 + (k + 1)) j)) / M := by
    unfold Rf; ring
  have h6 := div_le_div_of_nonneg_right h5 hM.le
  have e2 : η * M * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) / M =
      η * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) := by field_simp
  rw [e2] at h6
  have h7 : η / 4 * (hl nm a b (n0 + (k + 1)) / A + ε / M) ≤
      η / 4 * (rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) +
        rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- on a leaf, f ≥ f(c) − ηMρ -/
theorem leaf_val {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f k)
    {x : Fin d → ℝ} (hx : x ∈ cell a b (n0 + k) j) :
    f (ctr a b (n0 + k) j) - η * M * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) ≤ f x := by
  cases k with
  | succ k =>
    have := (abs_le.1 ((G.leaf_succ hj).1 x hx)).1
    linarith
  | zero =>
    obtain ⟨hjA, hle⟩ := mem_leaves.1 hj
    have hab := G.hab
    have hM := G.hM
    have hA0 := G.hA0
    have hη0 := G.hη0
    have hjv : j ∈ allCells (n0 + 0) := Act_valid hab 0 hjA
    have hd1 := ndist_ctr_le (nm := nm) hab hx
    have hh := G.hlpos (n0 + 0)
    have c2 : M * hl nm a b (n0 + 0) ≤ η * τ / 2 := G.c2
    by_cases hlow : f (ctr a b (n0 + 0) j) - sInf (f '' Icc a b) ≤ τ
    · have h1 := G.cell_slope hjv (Nat.le_add_right _ _) hlow hx (ctr_mem_cell hab _ _)
      have h2 : η * M / A * ndist nm x (ctr a b (n0 + 0) j) ≤ η * M / A * hl nm a b (n0 + 0) :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
      have h3 : η * M / A * hl nm a b (n0 + 0) ≤
          η * M / A * (A * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have e : η * M / A * (A * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0)) =
          η * M * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0) := by field_simp
      have := (abs_le.1 h1).1
      linarith
    · push Not at hlow
      have hxD := cell_subset hab hjv hx
      have hcD := cell_subset hab hjv (ctr_mem_cell hab (n0 + 0) j)
      have h1 := G.hyp.lip x hxD _ hcD
      have h2 : M * ndist nm x (ctr a b (n0 + 0) j) ≤ M * hl nm a b (n0 + 0) :=
        mul_le_mul_of_nonneg_left hd1 hM.le
      have hb := G.bet_le 0
      have e : M * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0) =
          f (ctr a b (n0 + 0) j) - bet nm a b M ε A n0 f 0 + ε := by
        unfold rho; field_simp
      have h3 : M * hl nm a b (n0 + 0) / A ≤ M * hl nm a b (n0 + 0) :=
        div_le_self (by positivity) G.hA
      have hτ0 := G.hτ0
      have hε := G.hε
      have hη := G.hη
      have h4 : η * τ ≤ τ / 4 := by nlinarith
      have h5 : η / 4 * (M * hl nm a b (n0 + 0) / A + ε) ≤ 1 / 16 * (M * hl nm a b (n0 + 0) / A + ε) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h6 : τ / 2 ≤ M * rho a b M ε f (n0 + 0) j (bet nm a b M ε A n0 f 0) := by
        rw [e]; linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hη0.le
      have := (abs_le.1 h1).1
      nlinarith

/-- side/(T r) ≤ A for every leaf -/
theorem leaf_side_le {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f k) (i : Fin d) :
    cside a b (n0 + k) i / (T * ((1 - η) * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))) ≤ A := by
  obtain ⟨hjA, hle⟩ := mem_leaves.1 hj
  have hρ := G.rho_pos hjA
  have hA0 := G.hA0
  have hT := G.hT
  have hη := G.hη
  have hη0 := G.hη0
  have h3 : 3 ≤ T * (1 - η) := by nlinarith
  rw [div_le_iff₀ (by have : 0 < 1 - η := by linarith
                      positivity)]
  have h1 := cside_le_hl (nm := nm) (n0 + k) i G.hab
  have h2 := mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ A * rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k))
  nlinarith

/-- side ≥ T r/η for a leaf of level > n0 -/
theorem leaf_side_ge {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f (k + 1)) (i : Fin d) :
    1 / η ≤ cside a b (n0 + (k + 1)) i /
      (T * ((1 - η) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)))) := by
  obtain ⟨hjA, hle⟩ := mem_leaves.1 hj
  have hρ := G.rho_pos hjA
  have hA0 := G.hA0
  have hT := G.hT
  have hη := G.hη
  have hη0 := G.hη0
  have h1 := (G.leaf_succ hj).2.1
  have h2 := G.hside (n0 + (k + 1)) i
  have hc := cside_pos G.hab (n0 + (k + 1)) i
  have hpos : 0 < T * ((1 - η) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))) := by
    have : 0 < 1 - η := by linarith
    positivity
  rw [le_div_iff₀ hpos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hη0]
  generalize rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) = ρ at *
  generalize hl nm a b (n0 + (k + 1)) = h at *
  generalize cside a b (n0 + (k + 1)) i = s at *
  -- ρ ≤ 5/2 * (h/A),  5 T h ≤ A η s
  have h3 : ρ * A ≤ 5 / 2 * h := by
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hA0.ne'] at this
  have h4 : T * ρ * A ≤ s * η * A / 2 := by
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ T)
    nlinarith
  have h5 : T * ρ ≤ s * η / 2 := by
    have : T * ρ * A ≤ s * η / 2 * A := by linarith
    exact le_of_mul_le_mul_right this hA0
  have h6 : T * ((1 - η) * ρ) ≤ T * ρ := by
    have : 0 ≤ T * ρ := by positivity
    nlinarith
  have : 0 ≤ s * η := by positivity
  linarith

/-- (T/η)·(1+3η/2)ρ ≤ side for a leaf of level > n0 -/
theorem leaf_side_big {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ leaves nm a b M ε A n0 f (k + 1)) (i : Fin d) :
    T / η ≤ cside a b (n0 + (k + 1)) i /
      ((1 + 3 * η / 2) * rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1))) := by
  obtain ⟨hjA, hle⟩ := mem_leaves.1 hj
  have hρ := G.rho_pos hjA
  have hA0 := G.hA0
  have hT := G.hT
  have hη := G.hη
  have hη0 := G.hη0
  have h1 := (G.leaf_succ hj).2.1
  have h2 := G.hside (n0 + (k + 1)) i
  have hc := cside_pos G.hab (n0 + (k + 1)) i
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hη0]
  generalize rho a b M ε f (n0 + (k + 1)) j (bet nm a b M ε A n0 f (k + 1)) = ρ at *
  generalize hl nm a b (n0 + (k + 1)) = h at *
  generalize cside a b (n0 + (k + 1)) i = s at *
  have h3 : ρ * A ≤ 5 / 2 * h := by
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hA0.ne'] at this
  have h4 : T * (2 * ρ) * A ≤ s * η * A := by
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ T)
    nlinarith
  have h5 : T * (2 * ρ) ≤ s * η := le_of_mul_le_mul_right h4 hA0
  have h6 : T * ((1 + 3 * η / 2) * ρ) ≤ T * (2 * ρ) := by
    have : 0 ≤ T * ρ := by positivity
    nlinarith
  linarith

end Good

/-- the Phase 2 points of a cell: every point of the cell is within r of one of them -/
theorem leafPts_cover {ρ : ℝ} {CT : Finset (Fin d → ℝ)} (hab : ∀ k, a k < b k) (hT : 0 < T)
    (hr : 0 < (1 - η) * ρ) (hC : IsCover nm T CT) {n : ℕ} {j : Fin d → ℕ} {x : Fin d → ℝ}
    (hx : x ∈ cell a b n j) :
    ∃ p ∈ leafPts a b T η CT n j ρ, ndist nm x p ≤ (1 - η) * ρ ∧ p ∈ cell a b n j := by
  have hs : 0 < T * ((1 - η) * ρ) := mul_pos hT hr
  have hNpos : ∀ k, 0 < ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ :=
    fun k => Nat.ceil_pos.2 (div_pos (cside_pos hab n k) hs)
  have hu0 : ∀ k, 0 ≤ x k - clo a b n j k := fun k => sub_nonneg.2 (hx.1 k)
  have huc : ∀ k, x k - clo a b n j k ≤ cside a b n k := by
    intro k
    have := hx.2 k
    simp only [chi, clo] at this ⊢
    linarith
  let i : Fin d → ℕ := fun k =>
    min ⌊(x k - clo a b n j k) / (T * ((1 - η) * ρ))⌋₊ (⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ - 1)
  have hi : ∀ k, i k < ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ := fun k => by
    have := hNpos k; simp only [i]; omega
  have hlow : ∀ k, (i k : ℝ) * (T * ((1 - η) * ρ)) ≤ x k - clo a b n j k := by
    intro k
    have h1 : ((i k : ℕ) : ℝ) ≤ (x k - clo a b n j k) / (T * ((1 - η) * ρ)) :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (div_nonneg (hu0 k) hs.le))
    rwa [le_div_iff₀ hs] at h1
  have hup : ∀ k, x k - clo a b n j k ≤ ((i k : ℝ) + 1) * (T * ((1 - η) * ρ)) := by
    intro k
    by_cases hm : ⌊(x k - clo a b n j k) / (T * ((1 - η) * ρ))⌋₊ ≤
        ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ - 1
    · have e : i k = ⌊(x k - clo a b n j k) / (T * ((1 - η) * ρ))⌋₊ := min_eq_left hm
      have h2 := Nat.lt_floor_add_one ((x k - clo a b n j k) / (T * ((1 - η) * ρ)))
      rw [div_lt_iff₀ hs] at h2
      rw [e]; exact h2.le
    · push Not at hm
      have e : i k = ⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ - 1 := min_eq_right hm.le
      have e2 : ((i k : ℝ) + 1) = (⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ : ℝ) := by
        rw [e, Nat.cast_sub (hNpos k)]; push_cast; ring
      rw [e2]
      have h3 : cside a b n k / (T * ((1 - η) * ρ)) ≤ (⌈cside a b n k / (T * ((1 - η) * ρ))⌉₊ : ℝ) :=
        Nat.le_ceil _
      rw [div_le_iff₀ hs] at h3
      exact (huc k).trans h3
  let y : Fin d → ℝ := fun k =>
    (x k - clo a b n j k - i k * (T * ((1 - η) * ρ))) / ((1 - η) * ρ)
  have hy : y ∈ cube d T := by
    intro k
    constructor
    · exact div_nonneg (sub_nonneg.2 (hlow k)) hr.le
    · show (x k - clo a b n j k - i k * (T * ((1 - η) * ρ))) / ((1 - η) * ρ) ≤ T
      rw [div_le_iff₀ hr]; have := hup k; linarith
  obtain ⟨c, hc, hdc⟩ := hC y hy
  refine ⟨clampv (clo a b n j) (chi a b n j)
    (fun k => clo a b n j k + T * ((1 - η) * ρ) * i k + (1 - η) * ρ * c k), ?_, ?_,
    clampv_mem (clo_le_chi hab n j) _⟩
  · simp only [leafPts, List.mem_map, Finset.mem_toList, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range]
    exact ⟨(i, c), ⟨hi, hc⟩, rfl⟩
  · refine (ndist_clampv_le hx).trans ?_
    have e : ndist nm x (fun k => clo a b n j k + T * ((1 - η) * ρ) * i k + (1 - η) * ρ * c k) =
        (1 - η) * ρ * ndist nm y c := by
      unfold ndist
      rw [show (1 - η) * ρ * nm.N (y - c) = nm.N (((1 - η) * ρ) • (y - c)) by
        rw [nm.smul', abs_of_pos hr]]
      congr 1; ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have ey : (1 - η) * ρ * y k = x k - clo a b n j k - i k * (T * ((1 - η) * ρ)) := by
        show (1 - η) * ρ * ((x k - clo a b n j k - i k * (T * ((1 - η) * ρ))) / ((1 - η) * ρ)) = _
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']
      rw [mul_sub, ey]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hdc hr.le
    linarith

namespace Good

variable (G : Good nm a b f M K ε A η T τ τf r0 n0)
include G

theorem K1_pos' : 0 < K1 nm a b M ε A n0 f := K1_pos G.hab G.hyp.hd G.hM G.hε G.hA0

theorem lt_K1 {k : ℕ} (h : Act nm a b M ε A n0 f k ≠ ∅) : k < K1 nm a b M ε A n0 f := by
  by_contra hc
  push Not at hc
  exact h (Act_empty_of_le hc (Act_K1 G.hab G.hyp.hd G.hM G.hε G.hA0))

theorem exists_phase1_le (k : ℕ) : ∃ p ∈ phase1 nm a b M ε A n0 f, f p ≤ bet nm a b M ε A n0 f k := by
  induction k with
  | zero =>
    have h := le_refl (bet nm a b M ε A n0 f 0)
    conv_lhs at h => rw [bet_zero]
    rw [Finset.fold_min_le] at h
    rcases h with h | ⟨j, hj, h⟩
    · refine ⟨ctr a b (n0 + 0) 0, mem_phase1.2 ⟨0, G.K1_pos', 0, ?_, rfl⟩, h⟩
      rw [Act_zero, mem_allCells]; intro k; positivity
    · exact ⟨ctr a b (n0 + 0) j, mem_phase1.2 ⟨0, G.K1_pos', j, hj, rfl⟩, h⟩
  | succ k ih =>
    have h := le_refl (bet nm a b M ε A n0 f (k + 1))
    conv_lhs at h => rw [bet_succ]
    rw [Finset.fold_min_le] at h
    rcases h with h | ⟨j, hj, h⟩
    · obtain ⟨p, hp, hpk⟩ := ih
      exact ⟨p, hp, hpk.trans h⟩
    · have hne : Act nm a b M ε A n0 f (k + 1) ≠ ∅ := Finset.ne_empty_of_mem hj
      exact ⟨ctr a b (n0 + (k + 1)) j, mem_phase1.2 ⟨k + 1, G.lt_K1 hne, j, hj, rfl⟩, h⟩

theorem beta12_le (CT : Finset (Fin d → ℝ)) (k : ℕ) :
    beta12 nm a b M ε A n0 T η CT f ≤ bet nm a b M ε A n0 f k := by
  obtain ⟨p, hp, hpk⟩ := G.exists_phase1_le k
  have hb : BddBelow (f '' {p | p ∈ L12 nm a b M ε A n0 T η CT f}) :=
    ((List.finite_toSet (L12 nm a b M ε A n0 T η CT f)).image f).bddBelow
  have hmem : p ∈ L12 nm a b M ε A n0 T η CT f := by
    simp only [L12, List.mem_append]; exact Or.inl hp
  exact (csInf_le hb (mem_image_of_mem f hmem)).trans hpk

/-- the Phase 3 test succeeds -/
theorem coverOK {CT : Finset (Fin d → ℝ)} (hC : IsCover nm T CT) :
    coverOK nm a b M ε A n0 T η CT f := by
  intro x hx
  have hab := G.hab
  have hM := G.hM
  obtain ⟨k, hk, hleaf⟩ := exists_leaf hab hx (Act_K1 (n0 := n0) (f := f) hab G.hyp.hd hM G.hε G.hA0)
  have hjA := leaves_subset k hleaf
  have hρ := G.rho_pos hjA
  have hη := G.hη
  have hη0 := G.hη0
  have hxc := mem_cell_idx hab hx (n0 + k)
  obtain ⟨p, hp, hdp, hpc⟩ := leafPts_cover (CT := CT) hab (by linarith [G.hT] : 0 < T)
    (by have : 0 < 1 - η := by linarith
        positivity : 0 < (1 - η) * rho a b M ε f (n0 + k) (idx a b (n0 + k) x) (bet nm a b M ε A n0 f k))
    hC hxc
  have hmem : p ∈ L12 nm a b M ε A n0 T η CT f := by
    simp only [L12, List.mem_append]
    exact Or.inr (mem_phase2.2 ⟨k, hk, _, hleaf, hp⟩)
  refine ⟨p, hmem, ?_⟩
  have hv := G.leaf_val hleaf hpc
  have hb := G.beta12_le CT k
  have e : M * rho a b M ε f (n0 + k) (idx a b (n0 + k) x) (bet nm a b M ε A n0 f k) =
      f (ctr a b (n0 + k) (idx a b (n0 + k) x)) - bet nm a b M ε A n0 f k + ε := by
    unfold rho; field_simp
  have h1 := mul_le_mul_of_nonneg_left hdp hM.le
  nlinarith

end Good

end C2

end CoveringDensity
