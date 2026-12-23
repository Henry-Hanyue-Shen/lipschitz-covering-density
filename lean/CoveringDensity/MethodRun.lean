import CoveringDensity.MethodRounds

/-! # The method as a sequential deterministic method

`next nm a b M ε` maps the list of past (point, value) pairs to the next query (`none` = stop),
`output nm a b M ε` maps the final list to the returned point. Both depend on (a, b, M, ε) only.
Main results: `method_run` (the run on ANY f queries exactly the points `pts nm a b M ε f`, in this
order, then stops, and returns `ret nm a b M ε f`) and `method_guarantee`. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

/-! ### generic facts on `seqHist` -/

theorem seqHist_succ_some {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) (n : ℕ) {x : E}
    (h : next (seqHist next f n) = some x) :
    seqHist next f (n + 1) = seqHist next f n ++ [(x, f x)] := by
  simp [seqHist, h]

theorem seqHist_length_le {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) (n : ℕ) :
    (seqHist next f n).length ≤ n := by
  induction n with
  | zero => simp [seqHist]
  | succ n ih =>
    cases h : next (seqHist next f n) with
    | none => rw [seqHist_succ_none next f n h]; omega
    | some x => rw [seqHist_succ_some next f n h]; simp; omega

theorem seqHist_frozen {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) (i : ℕ)
    (h : next (seqHist next f i) = none) (j : ℕ) :
    seqHist next f (i + j) = seqHist next f i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : next (seqHist next f (i + j)) = none := by rw [ih]; exact h
    rw [← Nat.add_assoc, seqHist_succ_none next f (i + j) this, ih]

/-- if the history after n steps has n entries, the method did not stop before step n -/
theorem seqHist_isSome {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) (n : ℕ)
    (hn : (seqHist next f n).length = n) : ∀ i < n, (next (seqHist next f i)).isSome := by
  intro i hi
  by_contra hc
  have hnone : next (seqHist next f i) = none := by simpa using hc
  have := seqHist_frozen next f i hnone (n - i)
  rw [Nat.add_sub_of_le hi.le] at this
  have h2 := seqHist_length_le next f i
  rw [← this, hn] at h2
  omega

theorem zip_map_pair {E : Type} (L : List E) (f : E → ℝ) :
    L.zip (L.map f) = L.map (fun x => (x, f x)) := by
  induction L <;> simp_all

section Lookup
open scoped Classical

/-- the value recorded in the history h at the point x (0 if x was not queried) -/
noncomputable def lookup {E : Type} (h : List (E × ℝ)) (x : E) : ℝ :=
  if hx : ∃ v, (x, v) ∈ h then hx.choose else 0

theorem lookup_map {E : Type} (f : E → ℝ) {L : List E} {x : E} (hx : x ∈ L) :
    lookup (L.map (fun y => (y, f y))) x = f x := by
  have hex : ∃ v, (x, v) ∈ L.map (fun y => (y, f y)) := ⟨f x, List.mem_map.2 ⟨x, hx, rfl⟩⟩
  unfold lookup
  rw [dif_pos hex]
  obtain ⟨y, -, he⟩ := List.mem_map.1 hex.choose_spec
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [← h2, h1]

end Lookup

/-! ### the parameters are admissible -/

section Params
open scoped Classical
variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {M ε : ℝ}

theorem mDel_pos (hd : 1 ≤ d) (hab : ∀ k, a k < b k) : 0 < Del nm a b :=
  lt_of_lt_of_le (abs_pos.2 (sub_pos.2 (hab ⟨0, hd⟩)).ne') (nm.abs_le' (b - a) ⟨0, hd⟩)

theorem mLam_ge (a b : Fin d → ℝ) (M ε : ℝ) : 4 ≤ pLam nm a b M ε := Lam_ge _ _

theorem pT_pos (a b : Fin d → ℝ) (M ε : ℝ) : 0 < pT nm a b M ε := by
  have := mLam_ge (nm := nm) a b M ε
  unfold pT; linarith

theorem pEta_pos (a b : Fin d → ℝ) (M ε : ℝ) : 0 < pEta nm a b M ε := by
  have := mLam_ge (nm := nm) a b M ε
  unfold pEta; positivity

theorem pEta_lt_one (a b : Fin d → ℝ) (M ε : ℝ) : pEta nm a b M ε < 1 := by
  have := mLam_ge (nm := nm) a b M ε
  unfold pEta
  rw [div_lt_one (by linarith)]; linarith

theorem mMinSide_pos (hd : 1 ≤ d) (hab : ∀ k, a k < b k) : 0 < minSide a b := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin d => b k - a k)
  unfold minSide; rw [← hk]; exact sub_pos.2 (hab k)

theorem pA_pos (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (M ε : ℝ) : 0 < pA nm a b M ε := by
  have h1 := mDel_pos (nm := nm) hd hab
  have h2 := pT_pos (nm := nm) a b M ε
  have h3 := pEta_pos (nm := nm) a b M ε
  have h4 := mMinSide_pos hd hab
  unfold pA; positivity

theorem pCT_nonempty (a b : Fin d → ℝ) (M ε : ℝ) : (pCT nm a b M ε).Nonempty := by
  have hT := pT_pos (nm := nm) a b M ε
  unfold pCT
  rw [dif_pos (ncov_spec nm (pT nm a b M ε))]
  obtain ⟨c, hc, -⟩ := (ncov_spec nm (pT nm a b M ε)).choose_spec.1 0
    (fun k => show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ pT nm a b M ε from ⟨le_rfl, hT.le⟩)
  exact ⟨c, hc⟩

theorem pnstar_spec (a b : Fin d → ℝ) (hM : 0 < M) (hε : 0 < ε) :
    hl nm a b (pnstar nm a b M ε) ≤ ε / M := by
  have hpos : 0 < ε / M := div_pos hε hM
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Del nm a b / 2 / (ε / M)) (one_lt_two : (1 : ℝ) < 2)
  have hmem : n ∈ {n : ℕ | hl nm a b n ≤ ε / M} := by
    show hl nm a b n ≤ ε / M
    unfold hl
    rw [div_lt_iff₀ hpos] at hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact Nat.sInf_mem (s := {n : ℕ | hl nm a b n ≤ ε / M}) ⟨n, hmem⟩

end Params

/-! ### the round method and the sequential method -/

section Method
open scoped Classical
variable {d : ℕ} {nm : BoxNorm d}

/-- number of Phase 1 levels of the method on f -/
noncomputable def pK (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) (f : (Fin d → ℝ) → ℝ) : ℕ :=
  K1 nm a b M ε (pA nm a b M ε) (pn0 nm a b M ε) f

/-- round r of the method with the parameters of `CoveringDensity.Parameters`, computed from g -/
noncomputable def pbatch (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) (r : ℕ) (g : (Fin d → ℝ) → ℝ) :
    List (Fin d → ℝ) :=
  rbatch nm a b M ε (pA nm a b M ε) (pn0 nm a b M ε) (pT nm a b M ε) (pEta nm a b M ε) (pCT nm a b M ε)
    (pnstar nm a b M ε) r g

/-- the method in rounds: the state is (round number, history); the next round is recomputed
from the function that looks the values up in the history -/
noncomputable def RM (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) : RoundMethod (Fin d → ℝ) where
  σ := ℕ × List ((Fin d → ℝ) × ℝ)
  init := (0, [])
  batch := fun s => pbatch nm a b M ε s.1 (lookup s.2)
  update := fun s vals => (s.1 + 1, s.2 ++ (pbatch nm a b M ε s.1 (lookup s.2)).zip vals)

/-- THE METHOD: next query as a function of the list of past (point, value) pairs; `none` = stop.
It depends on (a, b, M, ε) only. -/
noncomputable def next {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) :
    List ((Fin d → ℝ) × ℝ) → Option (Fin d → ℝ) :=
  (RM nm a b M ε).toSeq

/-- the returned point as a function of the final list of (point, value) pairs -/
noncomputable def output {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε : ℝ) :
    List ((Fin d → ℝ) × ℝ) → (Fin d → ℝ) :=
  fun h => ret nm a b M ε (lookup h)

variable {a b : Fin d → ℝ} {M ε : ℝ}

theorem pbatch_congr (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    {f g : (Fin d → ℝ) → ℝ} (r : ℕ) (H : ∀ s < r, ∀ p ∈ pbatch nm a b M ε s f, g p = f p) :
    pbatch nm a b M ε r g = pbatch nm a b M ε r f :=
  rbatch_congr hab hd hM hε (pA_pos hd hab M ε) r H

theorem pbatch_stop (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) (k : ℕ) (hk : pbatch nm a b M ε k f = []) :
    pbatch nm a b M ε (k + 1) f = [] := by
  have hA := pA_pos (nm := nm) hd hab M ε
  by_cases h1 : k < pK nm a b M ε f
  · exfalso
    unfold pbatch at hk
    rw [rbatch_lt h1] at hk
    exact lvl_ne_nil h1 hk
  · by_cases h2 : k = pK nm a b M ε f
    · exfalso
      unfold pbatch at hk
      rw [h2] at hk
      unfold pK at hk
      rw [rbatch_K1 hab hd hM hε hA] at hk
      exact phase2_ne_nil hab hd hM hε hA (pT_pos a b M ε) (pEta_lt_one a b M ε)
        (pCT_nonempty a b M ε) hk
    · have h3 : pK nm a b M ε f + 1 + 1 ≤ k + 1 := by omega
      exact rbatch_ge hab hd hM hε hA h3

theorem pbatch_end (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) : pbatch nm a b M ε (pK nm a b M ε f + 1 + 1) f = [] :=
  rbatch_ge hab hd hM hε (pA_pos hd hab M ε) le_rfl

theorem pts_eq_rounds (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) :
    (List.range (pK nm a b M ε f + 1 + 1)).flatMap (fun s => pbatch nm a b M ε s f) = pts nm a b M ε f :=
  rounds_eq hab hd hM hε (pA_pos hd hab M ε)

theorem RM_state (a b : Fin d → ℝ) (M ε : ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∀ r, (RM nm a b M ε).state f r = (r, (RM nm a b M ε).hist f r) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    show (RM nm a b M ε).update ((RM nm a b M ε).state f r)
        (((RM nm a b M ε).batch ((RM nm a b M ε).state f r)).map f) =
      (r + 1, (RM nm a b M ε).hist f r ++
        ((RM nm a b M ε).batch ((RM nm a b M ε).state f r)).map (fun x => (x, f x)))
    rw [ih]
    exact congrArg (fun l => (r + 1, (RM nm a b M ε).hist f r ++ l)) (zip_map_pair _ f)

theorem RM_batch_of_hist (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) (r : ℕ)
    (hr : (RM nm a b M ε).hist f r =
      ((List.range r).flatMap (fun s => pbatch nm a b M ε s f)).map (fun x => (x, f x))) :
    (RM nm a b M ε).batch ((RM nm a b M ε).state f r) = pbatch nm a b M ε r f := by
  rw [RM_state]
  show pbatch nm a b M ε r (lookup ((RM nm a b M ε).hist f r)) = pbatch nm a b M ε r f
  rw [hr]
  refine pbatch_congr hd hab hM hε r fun s hs p hp => ?_
  exact lookup_map f (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, hp⟩)

/-- the history after r rounds consists of the first r rounds of f -/
theorem RM_hist (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) : ∀ r, (RM nm a b M ε).hist f r =
      ((List.range r).flatMap (fun s => pbatch nm a b M ε s f)).map (fun x => (x, f x)) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    show (RM nm a b M ε).hist f r ++
        ((RM nm a b M ε).batch ((RM nm a b M ε).state f r)).map (fun x => (x, f x)) = _
    rw [RM_batch_of_hist hd hab hM hε f r ih, ih, List.range_succ, List.flatMap_append,
      List.map_append]
    simp

theorem RM_batch (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) (r : ℕ) :
    (RM nm a b M ε).batch ((RM nm a b M ε).state f r) = pbatch nm a b M ε r f :=
  RM_batch_of_hist hd hab hM hε f r (RM_hist hd hab hM hε f r)

/-- the output computed from the full history is `ret` -/
theorem output_map (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) :
    output nm a b M ε ((pts nm a b M ε f).map (fun x => (x, f x))) = ret nm a b M ε f :=
  (congrAll (nstar := pnstar nm a b M ε) (T := pT nm a b M ε) (η := pEta nm a b M ε) (CT := pCT nm a b M ε)
    (n0 := pn0 nm a b M ε) (f := f) hab hd hM hε (pA_pos hd hab M ε)
    (fun _ hp => lookup_map f hp)).2

/-- the returned point is a queried point with the least value -/
theorem ret_spec (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) :
    ret nm a b M ε f ∈ pts nm a b M ε f ∧ ∀ p ∈ pts nm a b M ε f, f (ret nm a b M ε f) ≤ f p :=
  xhat_spec hab hd hM hε (pA_pos hd hab M ε)

theorem pts_subset (hab : ∀ k, a k < b k) (M ε : ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∀ x ∈ pts nm a b M ε f, x ∈ Icc a b := fun _ hx => allPts_subset hab hx

/-- the balls {x : M ndist(x,s) ≤ f(s) − f(x̂) + ε} over the queried points s cover D -/
theorem pts_cover (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) :
    ∀ x ∈ Icc a b, ∃ p ∈ pts nm a b M ε f, M * ndist nm x p ≤ f p - f (ret nm a b M ε f) + ε :=
  final_cover hab hd hM hε (pA_pos hd hab M ε) (pnstar_spec a b hM hε)

/-- **Run of the method.** For EVERY f (no regularity): the sequential method `next nm a b M ε` queries
exactly the points `pts nm a b M ε f`, in this order, and then stops; all queries lie in D; the output
is `ret nm a b M ε f`, a queried point with the least value. -/
theorem method_run (hd : 1 ≤ d) {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) {M ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (f : (Fin d → ℝ) → ℝ) :
    (∀ i < (pts nm a b M ε f).length, (next nm a b M ε (seqHist (next nm a b M ε) f i)).isSome) ∧
    next nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length) = none ∧
    seqHist (next nm a b M ε) f (pts nm a b M ε f).length =
      (pts nm a b M ε f).map (fun x => (x, f x)) ∧
    (∀ x ∈ pts nm a b M ε f, x ∈ Icc a b) ∧
    output nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length) = ret nm a b M ε f ∧
    ret nm a b M ε f ∈ pts nm a b M ε f ∧
    ∀ p ∈ pts nm a b M ε f, f (ret nm a b M ε f) ≤ f p := by
  have hH : (RM nm a b M ε).hist f (pK nm a b M ε f + 1 + 1) =
      (pts nm a b M ε f).map (fun x => (x, f x)) := by
    rw [RM_hist hd hab hM hε f, pts_eq_rounds hd hab hM hε f]
  have hstop : ∀ k, (RM nm a b M ε).batch ((RM nm a b M ε).state f k) = [] →
      (RM nm a b M ε).batch ((RM nm a b M ε).state f (k + 1)) = [] := by
    intro k hk
    rw [RM_batch hd hab hM hε] at hk ⊢
    exact pbatch_stop hd hab hM hε f k hk
  have spec := (RM nm a b M ε).toSeq_spec f (pK nm a b M ε f + 1 + 1) hstop
  have e1 : seqHist (next nm a b M ε) f (pts nm a b M ε f).length =
      (pts nm a b M ε f).map (fun x => (x, f x)) := by
    have := spec.1
    rw [hH, List.length_map] at this
    exact this
  have e2 : next nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length) = none := by
    rw [e1, ← hH]
    exact spec.2 (by rw [RM_batch hd hab hM hε]; exact pbatch_end hd hab hM hε f)
  refine ⟨seqHist_isSome _ _ _ (by rw [e1, List.length_map]), e2, e1, pts_subset hab M ε f, ?_,
    ret_spec hd hab hM hε f⟩
  rw [e1]
  exact output_map hd hab hM hε f

/-- **Guarantee.** For every f, every u that is M-Lipschitz (ndist) on D and agrees with f at
the queried points satisfies u(x̂) − u(y) ≤ ε on D, i.e. property (G). -/
theorem method_guarantee (hd : 1 ≤ d) {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (f u : (Fin d → ℝ) → ℝ)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y)
    (huf : ∀ p ∈ pts nm a b M ε f, u p = f p) :
    ∀ y ∈ Icc a b, u (ret nm a b M ε f) - u y ≤ ε := by
  intro y hy
  obtain ⟨p, hp, hpy⟩ := pts_cover hd hab hM hε f y hy
  have h1 := huf _ (ret_spec hd hab hM hε f).1
  have h2 := huf p hp
  have h3 := (abs_le.1 (hu p (pts_subset hab M ε f p hp) y hy)).2
  rw [ndist_comm nm] at h3
  linarith

end Method

end CoveringDensity

