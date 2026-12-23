import CoveringDensity.Parameters

/-! Count of evaluations, block 1: the standing "small ε" conditions (`Good`), low cells,
the bound on β_n − m. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

section C1
open scoped Classical

variable {d : ℕ} {nm : BoxNorm d}

/-- everything that "ε small" has to provide (generic parameters A, η, T, n0) -/
structure Good (nm : BoxNorm d) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M K ε A η T τ τf r0 : ℝ) (n0 : ℕ) :
    Prop where
  hyp : Hyp nm a b f M K
  hK : 0 < K
  hε : 0 < ε
  hA : 1 ≤ A
  hη0 : 0 < η
  hη : η ≤ 1 / 4
  hT : 4 ≤ T
  hball : ∀ xs ∈ Xstar a b f, ∀ x, ndist nm x xs < r0 → x ∈ Icc a b
  htau : ∀ x ∈ Icc a b, f x - sInf (f '' Icc a b) < τf → ∃ xs ∈ Xstar a b f, ndist nm x xs < r0 / 2
  hτ0 : 0 < τ
  hτf : 2 * τ < τf
  hsl : Real.sqrt (4 * K * τ) ≤ η * M / A
  c2 : M * hl nm a b n0 ≤ η * τ / 2
  c4 : 2 * K * A * hl nm a b n0 ≤ η * M
  c5 : 8 * K * A ^ 2 * ε ≤ η * M ^ 2
  hside : ∀ n i, 5 * T * hl nm a b n ≤ A * η * cside a b n i

variable {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K ε A η T τ τf r0 : ℝ} {n0 : ℕ}

/-- on a low cell the slope of f is small -/
theorem low_slope {L : ℝ} (h : Hyp nm a b f M K) (hK : 0 < K)
    (hball : ∀ xs ∈ Xstar a b f, ∀ x, ndist nm x xs < r0 → x ∈ Icc a b)
    (htau : ∀ x ∈ Icc a b, f x - sInf (f '' Icc a b) < τf → ∃ xs ∈ Xstar a b f, ndist nm x xs < r0 / 2)
    (hτf : 2 * τ < τf) (hτ0 : 0 ≤ τ) (hL : Real.sqrt (4 * K * τ) ≤ L)
    {n : ℕ} {j : Fin d → ℕ} (hj : j ∈ allCells n)
    (hlow : f (ctr a b n j) - sInf (f '' Icc a b) ≤ τ) (hh : M * hl nm a b n ≤ τ)
    {x y : Fin d → ℝ} (hx : x ∈ cell a b n j) (hy : y ∈ cell a b n j) :
    |f x - f y| ≤ L * ndist nm x y := by
  have hab := h.hab
  have hxD := cell_subset hab hj hx
  have hyD := cell_subset hab hj hy
  have hcD := cell_subset hab hj (ctr_mem_cell hab n j)
  refine (h.slope_small hK hball htau hτf hτ0 hxD hyD ?_).trans
    (mul_le_mul_of_nonneg_right hL (ndist_nonneg nm _ _))
  intro t ht
  have hz : y + t • (x - y) ∈ cell a b n j := segment_mem hx hy ht.1 ht.2
  have hzD := cell_subset hab hj hz
  have h1 := h.lip _ hzD _ hcD
  have h2 := ndist_ctr_le (nm := nm) hab hz
  have h3 : M * ndist nm (y + t • (x - y)) (ctr a b n j) ≤ M * hl nm a b n :=
    mul_le_mul_of_nonneg_left h2 h.hM.le
  have := (abs_le.1 h1).2
  linarith

/-- the chain of cells containing x: either still active at step k, or it met a leaf before -/
theorem chain_dich (hab : ∀ k, a k < b k) {x : Fin d → ℝ} (hx : x ∈ Icc a b) (k : ℕ) :
    idx a b (n0 + k) x ∈ Act nm a b M ε A n0 f k ∨
      ∃ i < k, idx a b (n0 + i) x ∈ leaves nm a b M ε A n0 f i := by
  induction k with
  | zero => exact Or.inl (by rw [Act_zero]; exact idx_valid _ _)
  | succ k ih =>
    rcases ih with h | ⟨i, hi, h⟩
    · rcases leaf_or_split h with h1 | hs
      · exact Or.inr ⟨k, Nat.lt_succ_self k, h1⟩
      · exact Or.inl (mem_Act_succ.2 ⟨_, hs, idx_succ hab hx (n0 + k)⟩)
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩

/-- β_n − m ≤ K h_n²/2 + 2 K A² ε²/M² -/
theorem bet_bound (h : Hyp nm a b f M K) (hA : 0 < A) (hε : 0 < ε)
    (c3 : A * K * hl nm a b n0 ≤ M) (k : ℕ) :
    bet nm a b M ε A n0 f k - sInf (f '' Icc a b) ≤
      K / 2 * hl nm a b (n0 + k) ^ 2 + 2 * K * A ^ 2 * ε ^ 2 / M ^ 2 := by
  have hab := h.hab
  have hM := h.hM
  have hK0 := h.hK
  obtain ⟨xs, hxsD, hmin⟩ := h.exists_min
  have hxs : xs ∈ Xstar a b f := ⟨hxsD, hmin⟩
  rw [h.m_eq hxs]
  have key : ∀ i, f (ctr a b (n0 + i) (idx a b (n0 + i) xs)) - f xs ≤ K / 2 * hl nm a b (n0 + i) ^ 2 := by
    intro i
    have hc : ctr a b (n0 + i) (idx a b (n0 + i) xs) ∈ Icc a b :=
      cell_subset hab (idx_valid _ _) (ctr_mem_cell hab _ _)
    have h1 := h.quad hxs hc
    have h2 := ndist_ctr_le (nm := nm) hab (mem_cell_idx hab hxsD (n0 + i))
    rw [ndist_comm nm] at h2
    have h3 : ndist nm (ctr a b (n0 + i) (idx a b (n0 + i) xs)) xs ^ 2 ≤ hl nm a b (n0 + i) ^ 2 :=
      pow_le_pow_left₀ (ndist_nonneg nm _ _) h2 2
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ K / 2)
    linarith
  have hpos : 0 ≤ 2 * K * A ^ 2 * ε ^ 2 / M ^ 2 := by positivity
  rcases chain_dich (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) hab hxsD k with
    hact | ⟨i, hi, hleaf⟩
  · have := bet_le_ctr hact
    have := key k
    linarith
  · obtain ⟨hiA, hle⟩ := mem_leaves.1 hleaf
    have hb1 : bet nm a b M ε A n0 f k ≤ bet nm a b M ε A n0 f i := bet_anti hi.le
    have hb2 := bet_le_ctr hiA
    have hk := key i
    have hbm : f xs ≤ bet nm a b M ε A n0 f i :=
      bet_ge (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) hab (m := f xs)
        (fun x hx => hmin x hx) i
    have hhpos : 0 < hl nm a b (n0 + i) := hl_pos hab h.hd _
    have hh0 : hl nm a b (n0 + i) ≤ hl nm a b n0 := hl_anti n0 (n0 + i) (Nat.le_add_right _ _) hab h.hd
    unfold rho at hle
    generalize hl nm a b (n0 + i) = hh at *
    have e1 : M * hh ≤ A * (K / 2 * hh ^ 2 + ε) := by
      have h4 : A * ((f (ctr a b (n0 + i) (idx a b (n0 + i) xs)) - bet nm a b M ε A n0 f i + ε) / M)
          ≤ A * ((K / 2 * hh ^ 2 + ε) / M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hM.le) hA.le
      have h5 := hle.trans h4
      rw [← mul_div_assoc, le_div_iff₀ hM] at h5
      linarith
    have e2 : A * K * hh ≤ M := (mul_le_mul_of_nonneg_left hh0 (by positivity)).trans c3
    have e2' := mul_le_mul_of_nonneg_right e2 hhpos.le
    have e3 : M * hh ≤ 2 * A * ε := by nlinarith
    have e4 : hh ≤ 2 * A * ε / M := by rw [le_div_iff₀ hM]; linarith
    have e5 : hh ^ 2 ≤ (2 * A * ε / M) ^ 2 := pow_le_pow_left₀ hhpos.le e4 2
    have e6 : K / 2 * hh ^ 2 ≤ K / 2 * (2 * A * ε / M) ^ 2 :=
      mul_le_mul_of_nonneg_left e5 (by positivity)
    have e7 : K / 2 * (2 * A * ε / M) ^ 2 = 2 * K * A ^ 2 * ε ^ 2 / M ^ 2 := by
      field_simp
    have : 0 ≤ K / 2 * hl nm a b (n0 + k) ^ 2 := by positivity
    linarith

namespace Good

variable (G : Good nm a b f M K ε A η T τ τf r0 n0)
include G

theorem hA0 : 0 < A := lt_of_lt_of_le one_pos G.hA
theorem hM : 0 < M := G.hyp.hM
theorem hab : ∀ k, a k < b k := G.hyp.hab
theorem hlpos (n : ℕ) : 0 < hl nm a b n := hl_pos G.hab G.hyp.hd n
theorem hl_le (k : ℕ) : hl nm a b (n0 + k) ≤ hl nm a b n0 :=
  hl_anti n0 (n0 + k) (Nat.le_add_right _ _) G.hab G.hyp.hd

/-- β_n − m ≤ (η/4)(M h_n/A + ε) -/
theorem bet_le (k : ℕ) :
    bet nm a b M ε A n0 f k - sInf (f '' Icc a b) ≤ η / 4 * (M * hl nm a b (n0 + k) / A + ε) := by
  have hA0 := G.hA0
  have hM := G.hM
  have hK := G.hK
  have hε := G.hε
  have hη0 := G.hη0
  have h0 := G.hlpos n0
  have c3 : A * K * hl nm a b n0 ≤ M := by
    have := G.c4
    have : η * M ≤ M := by nlinarith [G.hη]
    have : 0 ≤ A * K * hl nm a b n0 := by positivity
    linarith
  have hb := bet_bound G.hyp hA0 hε c3 k
  have hk := G.hlpos (n0 + k)
  have hk0 := G.hl_le k
  generalize hl nm a b (n0 + k) = hh at *
  have p1 : K / 2 * hh ^ 2 ≤ η / 4 * (M * hh / A) := by
    have e : 2 * K * A * hh ≤ η * M :=
      (mul_le_mul_of_nonneg_left hk0 (by positivity)).trans G.c4
    have e' := mul_le_mul_of_nonneg_right e hk.le
    rw [show η / 4 * (M * hh / A) = η * M * hh / (4 * A) by field_simp, le_div_iff₀ (by positivity)]
    nlinarith
  have p2 : 2 * K * A ^ 2 * ε ^ 2 / M ^ 2 ≤ η / 4 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right G.c5 hε.le
    nlinarith
  linarith

theorem eps_le_rho {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ Act nm a b M ε A n0 f k) :
    ε / M ≤ rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) := by
  have := bet_le_ctr hj
  unfold rho
  exact div_le_div_of_nonneg_right (by linarith) G.hM.le

theorem rho_pos {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ Act nm a b M ε A n0 f k) :
    0 < rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) :=
  lt_of_lt_of_le (div_pos G.hε G.hM) (G.eps_le_rho hj)

theorem rho_le_R {k : ℕ} {j : Fin d → ℕ} :
    rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) ≤ Rf a b f M ε (ctr a b (n0 + k) j) := by
  have := bet_ge (nm := nm) (M := M) (ε := ε) (A := A) (n0 := n0) (f := f) G.hab
    (m := sInf (f '' Icc a b)) (fun x hx => G.hyp.m_le hx) k
  unfold rho Rf
  exact div_le_div_of_nonneg_right (by linarith) G.hM.le

theorem R_le_rho {k : ℕ} {j : Fin d → ℕ} :
    Rf a b f M ε (ctr a b (n0 + k) j) ≤ rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) +
      η / 4 * (hl nm a b (n0 + k) / A + ε / M) := by
  have hM := G.hM
  have hA0 := G.hA0
  have hb := G.bet_le k
  have e : Rf a b f M ε (ctr a b (n0 + k) j) = rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) +
      (bet nm a b M ε A n0 f k - sInf (f '' Icc a b)) / M := by
    unfold rho Rf; ring
  have h1 := div_le_div_of_nonneg_right hb hM.le
  have e2 : η / 4 * (M * hl nm a b (n0 + k) / A + ε) / M = η / 4 * (hl nm a b (n0 + k) / A + ε / M) := by
    field_simp
  rw [e2] at h1
  linarith

/-- on a low cell of level ≥ n0 the slope of f is ≤ ηM/A -/
theorem cell_slope {n : ℕ} {j : Fin d → ℕ} (hj : j ∈ allCells n) (hn : n0 ≤ n)
    (hlow : f (ctr a b n j) - sInf (f '' Icc a b) ≤ τ)
    {x y : Fin d → ℝ} (hx : x ∈ cell a b n j) (hy : y ∈ cell a b n j) :
    |f x - f y| ≤ η * M / A * ndist nm x y := by
  refine low_slope G.hyp G.hK G.hball G.htau G.hτf G.hτ0.le G.hsl hj hlow ?_ hx hy
  have h1 : hl nm a b n ≤ hl nm a b n0 := hl_anti n0 n hn G.hab G.hyp.hd
  have h2 := mul_le_mul_of_nonneg_left h1 G.hM.le
  have h3 := G.c2
  have : η * τ ≤ τ := by nlinarith [G.hη, G.hτ0]
  have := G.hτ0
  linarith

/-- a split cell has R(c) ≤ (1+η/2) h/A -/
theorem split_R {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ splitC nm a b M ε A n0 f k) :
    Rf a b f M ε (ctr a b (n0 + k) j) ≤ (1 + η / 2) * (hl nm a b (n0 + k) / A) := by
  obtain ⟨hjA, hnot⟩ := mem_splitC.1 hj
  have hA0 := G.hA0
  have h1 : rho a b M ε f (n0 + k) j (bet nm a b M ε A n0 f k) < hl nm a b (n0 + k) / A := by
    rw [lt_div_iff₀ hA0, mul_comm]; exact lt_of_not_ge hnot
  have h2 := G.eps_le_rho hjA
  have h3 := G.R_le_rho (k := k) (j := j)
  have h4 : η / 4 * (hl nm a b (n0 + k) / A + ε / M) ≤ η / 4 * (hl nm a b (n0 + k) / A + hl nm a b (n0 + k) / A) :=
    mul_le_mul_of_nonneg_left (by linarith) (by have := G.hη0; positivity)
  nlinarith

/-- a split cell is low -/
theorem split_low {k : ℕ} {j : Fin d → ℕ} (hj : j ∈ splitC nm a b M ε A n0 f k) :
    f (ctr a b (n0 + k) j) - sInf (f '' Icc a b) ≤ τ := by
  have hM := G.hM
  have hA0 := G.hA0
  have hR := G.split_R hj
  have e : f (ctr a b (n0 + k) j) - sInf (f '' Icc a b) + ε = M * Rf a b f M ε (ctr a b (n0 + k) j) := by
    unfold Rf; field_simp
  have hk := G.hlpos (n0 + k)
  have hk0 := G.hl_le k
  have h1 : hl nm a b (n0 + k) / A ≤ hl nm a b (n0 + k) := div_le_self hk.le G.hA
  have h2 : (1 + η / 2) * (hl nm a b (n0 + k) / A) ≤ 2 * hl nm a b (n0 + k) := by
    have : 0 ≤ hl nm a b (n0 + k) / A := by positivity
    nlinarith [G.hη, G.hη0]
  have h3 := mul_le_mul_of_nonneg_left (hR.trans h2) hM.le
  have h4 := mul_le_mul_of_nonneg_left hk0 hM.le
  have h5 := G.c2
  have : η * τ ≤ τ / 4 := by nlinarith [G.hη, G.hτ0]
  have := G.hε
  have := G.hτ0
  linarith

/-- children of a split cell: slope bound and R(c') ≤ (5/2) h'/A -/
theorem child_facts {k : ℕ} {j j' : Fin d → ℕ} (hj : j ∈ splitC nm a b M ε A n0 f k)
    (hj' : j' ∈ children j) :
    (∀ x ∈ cell a b (n0 + k + 1) j',
      |f x - f (ctr a b (n0 + k + 1) j')| ≤ η * M * (hl nm a b (n0 + k + 1) / A)) ∧
    Rf a b f M ε (ctr a b (n0 + k + 1) j') ≤ 5 / 2 * (hl nm a b (n0 + k + 1) / A) := by
  have hab := G.hab
  have hM := G.hM
  have hA0 := G.hA0
  have hη0 := G.hη0
  have hjv : j ∈ allCells (n0 + k) := Act_valid hab k (splitC_subset k hj)
  have hlow := G.split_low hj
  have hc' : ctr a b (n0 + k + 1) j' ∈ cell a b (n0 + k) j :=
    child_cell_subset hab hj' (ctr_mem_cell hab _ _)
  have hsl : ∀ x ∈ cell a b (n0 + k + 1) j',
      |f x - f (ctr a b (n0 + k + 1) j')| ≤ η * M * (hl nm a b (n0 + k + 1) / A) := by
    intro x hx
    have h1 := G.cell_slope hjv (Nat.le_add_right _ _) hlow (child_cell_subset hab hj' hx) hc'
    have h2 := ndist_ctr_le (nm := nm) hab hx
    have h3 : η * M / A * ndist nm x (ctr a b (n0 + k + 1) j') ≤ η * M / A * hl nm a b (n0 + k + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : η * M / A * hl nm a b (n0 + k + 1) = η * M * (hl nm a b (n0 + k + 1) / A) := by ring
    linarith
  refine ⟨hsl, ?_⟩
  have h1 := G.cell_slope hjv (Nat.le_add_right _ _) hlow hc' (ctr_mem_cell hab _ _)
  rw [ndist_ctr_child hab hj'] at h1
  have hR := G.split_R hj
  have e : Rf a b f M ε (ctr a b (n0 + k + 1) j') = Rf a b f M ε (ctr a b (n0 + k) j) +
      (f (ctr a b (n0 + k + 1) j') - f (ctr a b (n0 + k) j)) / M := by
    unfold Rf; ring
  have h2 := div_le_div_of_nonneg_right (abs_le.1 h1).2 hM.le
  have e2 : η * M / A * hl nm a b (n0 + k + 1) / M = η * (hl nm a b (n0 + k + 1) / A) := by field_simp
  rw [e2] at h2
  have e3 : hl nm a b (n0 + k) = 2 * hl nm a b (n0 + k + 1) := by rw [hl_succ]; ring
  rw [e3, show 2 * hl nm a b (n0 + k + 1) / A = 2 * (hl nm a b (n0 + k + 1) / A) by ring] at hR
  have hX : 0 ≤ hl nm a b (n0 + k + 1) / A := by have := G.hlpos (n0 + k + 1); positivity
  nlinarith [G.hη]

end Good

end C1

end CoveringDensity
