import Mathlib

/-! # Norms on ℝ^d = Fin d → ℝ used by the covering-density theorem

`BoxNorm d` collects the properties of a norm that the proof uses. Instances: `lpNorm d p hp`
(1 ≤ p < ∞), `supNorm d` (p = ∞), `l1Norm d`.  `ndist nm x y = nm.N (x - y)` is the distance. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

/-- a norm on ℝ^d that is monotone in the absolute values of the coordinates and lies between
the sup norm and the ℓ¹ norm -/
structure BoxNorm (d : ℕ) where
  /-- the norm -/
  N : (Fin d → ℝ) → ℝ
  nonneg' : ∀ x, 0 ≤ N x
  smul' : ∀ (t : ℝ) (x : Fin d → ℝ), N (t • x) = |t| * N x
  add_le' : ∀ x y, N (x + y) ≤ N x + N y
  abs_le' : ∀ x k, |x k| ≤ N x
  le_sum' : ∀ x, N x ≤ ∑ k, |x k|
  mono' : ∀ x y, (∀ k, |x k| ≤ |y k|) → N x ≤ N y

namespace BoxNorm
variable {d : ℕ} (nm : BoxNorm d)

theorem map_zero : nm.N 0 = 0 := by
  have h := nm.smul' 0 0
  simpa using h

theorem map_neg (x : Fin d → ℝ) : nm.N (-x) = nm.N x := by
  have h := nm.smul' (-1) x
  simpa using h

theorem congr_abs {x y : Fin d → ℝ} (h : ∀ k, |x k| = |y k|) : nm.N x = nm.N y :=
  le_antisymm (nm.mono' x y fun k => (h k).le) (nm.mono' y x fun k => (h k).ge)

theorem single (k : Fin d) (t : ℝ) : nm.N (Pi.single k t) = |t| := by
  apply le_antisymm
  · refine (nm.le_sum' _).trans ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  · have := nm.abs_le' (Pi.single k t) k
    simpa using this

theorem sub_le (x y : Fin d → ℝ) : |nm.N x - nm.N y| ≤ nm.N (x - y) := by
  rw [abs_le]; constructor
  · have := nm.add_le' (y - x) x
    rw [sub_add_cancel] at this
    have h2 : nm.N (y - x) = nm.N (x - y) := by rw [← nm.map_neg, neg_sub]
    linarith
  · have := nm.add_le' (x - y) y
    rw [sub_add_cancel] at this
    linarith

/-- N x ≤ d r when all |x_k| ≤ r -/
theorem le_card_mul {x : Fin d → ℝ} {r : ℝ} (h : ∀ k, |x k| ≤ r) : nm.N x ≤ d * r := by
  refine (nm.le_sum' x).trans ?_
  calc ∑ k, |x k| ≤ ∑ _k : Fin d, r := Finset.sum_le_sum fun k _ => h k
    _ = d * r := by simp

end BoxNorm

/-- the distance of the norm -/
def ndist {d : ℕ} (nm : BoxNorm d) (x y : Fin d → ℝ) : ℝ := nm.N (x - y)

section basic
variable {d : ℕ} (nm : BoxNorm d)

theorem ndist_nonneg (x y : Fin d → ℝ) : 0 ≤ ndist nm x y := nm.nonneg' _

theorem ndist_comm (x y : Fin d → ℝ) : ndist nm x y = ndist nm y x := by
  unfold ndist; rw [← nm.map_neg, neg_sub]

theorem ndist_triangle (x y z : Fin d → ℝ) : ndist nm x z ≤ ndist nm x y + ndist nm y z := by
  unfold ndist
  have := nm.add_le' (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem ndist_sub (x y c : Fin d → ℝ) : ndist nm (x - c) (y - c) = ndist nm x y := by
  unfold ndist; rw [sub_sub_sub_cancel_right]

theorem ndist_self (x : Fin d → ℝ) : ndist nm x x = 0 := by
  unfold ndist; rw [sub_self]; exact nm.map_zero

theorem ndist_sub_zero (x y : Fin d → ℝ) : ndist nm (x - y) 0 = ndist nm x y := by
  unfold ndist; rw [sub_zero]

theorem ndist_zero_right (x : Fin d → ℝ) : ndist nm x 0 = nm.N x := by
  unfold ndist; rw [sub_zero]

theorem ndist_smul_sub (x y : Fin d → ℝ) (t : ℝ) : ndist nm (y + t • (x - y)) y = |t| * ndist nm x y := by
  unfold ndist; rw [add_sub_cancel_left, nm.smul']

theorem ndist_smul_sub' (x y : Fin d → ℝ) (t : ℝ) :
    ndist nm x (y + t • (x - y)) = |1 - t| * ndist nm x y := by
  unfold ndist; rw [← nm.smul']; congr 1
  ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem ndist_segment (x y z : Fin d → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ndist nm (y + t • (x - y)) z ≤ (1 - t) * ndist nm y z + t * ndist nm x z := by
  unfold ndist
  have e : y + t • (x - y) - z = (1 - t) • (y - z) + t • (x - z) := by
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (nm.add_le' _ _).trans ?_
  rw [nm.smul', nm.smul', abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]

theorem dist_le_ndist (x y : Fin d → ℝ) : dist x y ≤ ndist nm x y := by
  refine (dist_pi_le_iff (ndist_nonneg nm x y)).2 fun k => ?_
  rw [Real.dist_eq]
  exact nm.abs_le' (x - y) k

theorem ndist_le_dist (x y : Fin d → ℝ) : ndist nm x y ≤ d * dist x y := by
  refine nm.le_card_mul fun k => ?_
  rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist x y k

theorem BoxNorm.lipschitz : LipschitzWith (d : NNReal) nm.N :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    refine (nm.sub_le x y).trans ?_
    have := ndist_le_dist nm x y
    simpa [ndist] using this

theorem BoxNorm.continuous : Continuous nm.N := nm.lipschitz.continuous

theorem continuous_ndist (y : Fin d → ℝ) : Continuous fun x : Fin d → ℝ => ndist nm x y :=
  nm.continuous.comp (continuous_id.sub continuous_const)

/-- coordinates: |x_k − y_k| ≤ d(x,y) -/
theorem abs_sub_le_ndist (x y : Fin d → ℝ) (k : Fin d) : |x k - y k| ≤ ndist nm x y :=
  nm.abs_le' (x - y) k

/-- d(x,y) ≤ Σ_k |x_k − y_k| -/
theorem ndist_le_sum (x y : Fin d → ℝ) : ndist nm x y ≤ ∑ k, |x k - y k| :=
  nm.le_sum' (x - y)

/-- d(x,y) ≤ d r when |x_k − y_k| ≤ r for all k -/
theorem ndist_le_card_mul {x y : Fin d → ℝ} {r : ℝ} (h : ∀ k, |x k - y k| ≤ r) :
    ndist nm x y ≤ d * r := nm.le_card_mul h

/-- monotonicity in the coordinates -/
theorem ndist_le_of_abs_le {x y z : Fin d → ℝ} (h : ∀ k, |x k - y k| ≤ |z k|) :
    ndist nm x y ≤ nm.N z := nm.mono' _ _ h

theorem ndist_mono {x y x' y' : Fin d → ℝ} (h : ∀ k, |x k - y k| ≤ |x' k - y' k|) :
    ndist nm x y ≤ ndist nm x' y' := nm.mono' _ _ h

theorem ndist_smul (t : ℝ) (x y : Fin d → ℝ) : ndist nm (t • x) (t • y) = |t| * ndist nm x y := by
  unfold ndist; rw [← smul_sub, nm.smul']

end basic

/-! ### Instances -/

theorem le_sum_of {d : ℕ} (F : (Fin d → ℝ) → ℝ) (h0 : F 0 = 0)
    (hadd : ∀ x y, F (x + y) ≤ F x + F y) (hs : ∀ k t, F (Pi.single k t) ≤ |t|)
    (x : Fin d → ℝ) : F x ≤ ∑ k, |x k| := by
  classical
  have key : ∀ s : Finset (Fin d), F (∑ k ∈ s, Pi.single k (x k)) ≤ ∑ k ∈ s, |x k| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (hadd _ _).trans (add_le_add (hs k (x k)) ih)
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- the ℓ¹ norm Σ_k |x_k| -/
def l1Norm (d : ℕ) : BoxNorm d where
  N x := ∑ k, |x k|
  nonneg' x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  smul' t x := by simp [abs_mul, Finset.mul_sum]
  add_le' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_add_le _ _
  abs_le' x k := Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  le_sum' x := le_rfl
  mono' x y h := Finset.sum_le_sum fun k _ => h k

@[simp] theorem l1Norm_apply {d : ℕ} (x : Fin d → ℝ) : (l1Norm d).N x = ∑ k, |x k| := rfl

/-- the sup norm max_k |x_k| (it is the norm of the product space `Fin d → ℝ`) -/
noncomputable def supNorm (d : ℕ) : BoxNorm d where
  N x := ‖x‖
  nonneg' x := norm_nonneg x
  smul' t x := by rw [norm_smul, Real.norm_eq_abs]
  add_le' x y := norm_add_le x y
  abs_le' x k := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x k
  le_sum' x := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  mono' x y h := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    refine (h k).trans ?_
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y k

@[simp] theorem supNorm_apply {d : ℕ} (x : Fin d → ℝ) : (supNorm d).N x = ‖x‖ := rfl

/-- the sup norm is at most r exactly when all |x_k| ≤ r -/
theorem supNorm_le_iff {d : ℕ} (x : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (supNorm d).N x ≤ r ↔ ∀ k, |x k| ≤ r := by
  rw [supNorm_apply, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

/-- for d ≥ 1 the sup norm is the largest |x_k| -/
theorem supNorm_eq_iSup {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    (supNorm d).N x = ⨆ k, |x k| := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply le_antisymm
  · have h0 : 0 ≤ ⨆ k, |x k| := Real.iSup_nonneg fun k => abs_nonneg _
    exact (supNorm_le_iff x h0).2 fun k => le_ciSup (f := fun k => |x k|) (Finite.bddAbove_range _) k
  · exact ciSup_le fun k => (supNorm d).abs_le' x k

/-- the ℓ^p norm (Σ_k |x_k|^p)^(1/p), 1 ≤ p < ∞ -/
noncomputable def lpNorm (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : BoxNorm d :=
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpn : (0 : ℝ) ≤ 1 / p := one_div_nonneg.2 (by linarith)
  have hroot : ∀ t : ℝ, (|t| ^ p) ^ (1 / p) = |t| := fun t => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0, Real.rpow_one]
  have hadd : ∀ x y : Fin d → ℝ, (∑ k, |(x + y) k| ^ p) ^ (1 / p) ≤
      (∑ k, |x k| ^ p) ^ (1 / p) + (∑ k, |y k| ^ p) ^ (1 / p) := fun x y =>
    Real.Lp_add_le Finset.univ x y hp
  { N := fun x => (∑ k, |x k| ^ p) ^ (1 / p)
    nonneg' := fun x => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
    smul' := fun t x => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      have e : ∀ k, (|t| * |x k|) ^ p = |t| ^ p * |x k| ^ p := fun k =>
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
      simp only [e, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _), hroot]
    add_le' := hadd
    abs_le' := fun x k => by
      have h1 : |x k| ^ p ≤ ∑ j, |x j| ^ p :=
        Finset.single_le_sum (f := fun j => |x j| ^ p)
          (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ k)
      calc |x k| = (|x k| ^ p) ^ (1 / p) := (hroot _).symm
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 hpn
    le_sum' := fun x => by
      refine le_sum_of (fun x => (∑ k, |x k| ^ p) ^ (1 / p)) ?_ hadd ?_ x
      · simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
      · intro k t
        have : ∑ j, |(Pi.single k t : Fin d → ℝ) j| ^ p = |t| ^ p := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj, Real.zero_rpow hp0]
          · simp
        show (∑ j, |(Pi.single k t : Fin d → ℝ) j| ^ p) ^ (1 / p) ≤ |t|
        rw [this, hroot]
    mono' := fun x y h =>
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (abs_nonneg _) (h k) (by linarith)) hpn }

@[simp] theorem lpNorm_apply {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (x : Fin d → ℝ) :
    (lpNorm d p hp).N x = (∑ k, |x k| ^ p) ^ (1 / p) := rfl

theorem lpNorm_one {d : ℕ} (x : Fin d → ℝ) : (lpNorm d 1 le_rfl).N x = (l1Norm d).N x := by
  simp

end CoveringDensity
