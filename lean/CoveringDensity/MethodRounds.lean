import CoveringDensity.Parameters

/-! Phase structure of the method as rounds, and the fact that every round depends on f only
through the values at the points of the earlier rounds. -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

theorem argmin_congr {α : Type*} {f g : α → ℝ} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.argmin f = l.argmin g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.argmin_cons, List.argmin_cons, ← ih']
    cases hc : List.argmin f l with
    | none => rfl
    | some c =>
      show (if f c < f a then some c else some a) = (if g c < g a then some c else some a)
      rw [h c (List.mem_cons_of_mem _ (List.argmin_mem hc)), h a List.mem_cons_self]

section Defs
open scoped Classical
variable {d : ℕ} (nm : BoxNorm d) (a b : Fin d → ℝ) (M ε A : ℝ) (n0 : ℕ) (T η : ℝ) (CT : Finset (Fin d → ℝ))
  (nstar : ℕ)

/-- the centres evaluated at level n0 + k of Phase 1 -/
noncomputable def lvl (k : ℕ) (f : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) :=
  (Act nm a b M ε A n0 f k).toList.map (ctr a b (n0 + k))

/-- round r of the method, computed from a function g:
rounds 0..K1-1 are the levels of Phase 1, round K1 nm is Phase 2, round K1+1 is Phase 3 -/
noncomputable def rbatch (r : ℕ) (g : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) :=
  if Act nm a b M ε A n0 g r ≠ ∅ then lvl nm a b M ε A n0 r g
  else if r = K1 nm a b M ε A n0 g then phase2 nm a b M ε A n0 T η CT g
  else if r = K1 nm a b M ε A n0 g + 1 then phase3 nm a b M ε A n0 T η CT nstar g else []

end Defs

section Congr
open scoped Classical
variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {M ε A : ℝ} {n0 : ℕ} {T η : ℝ} {CT : Finset (Fin d → ℝ)}
  {nstar : ℕ} {f g : (Fin d → ℝ) → ℝ}

theorem P1_step1 {k : ℕ} (hP : P1 nm a b M ε A n0 g k = P1 nm a b M ε A n0 f k)
    (h : ∀ j ∈ Act nm a b M ε A n0 f k, g (ctr a b (n0 + k) j) = f (ctr a b (n0 + k) j)) :
    Act nm a b M ε A n0 g (k + 1) = Act nm a b M ε A n0 f (k + 1) := by
  have hs : splitC nm a b M ε A n0 g k = splitC nm a b M ε A n0 f k := by
    unfold splitC Act bet
    rw [hP]
    refine Finset.filter_congr fun j hj => ?_
    have hj' := h j hj
    simp only [rho, hj']
  rw [Act_succ, Act_succ, hs]

theorem P1_step2 {k : ℕ} (hP : P1 nm a b M ε A n0 g k = P1 nm a b M ε A n0 f k)
    (hA : Act nm a b M ε A n0 g (k + 1) = Act nm a b M ε A n0 f (k + 1))
    (h : ∀ j ∈ Act nm a b M ε A n0 f (k + 1),
      g (ctr a b (n0 + (k + 1)) j) = f (ctr a b (n0 + (k + 1)) j)) :
    P1 nm a b M ε A n0 g (k + 1) = P1 nm a b M ε A n0 f (k + 1) := by
  have hb : bet nm a b M ε A n0 g (k + 1) = bet nm a b M ε A n0 f (k + 1) := by
    rw [bet_succ, bet_succ, hA,
      show bet nm a b M ε A n0 g k = bet nm a b M ε A n0 f k from congrArg Prod.snd hP]
    exact Finset.fold_congr fun j hj => h j hj
  exact Prod.ext hA hb

/-- Phase 1 up to stage k depends only on f at the centres of stages ≤ k -/
theorem P1_congr (k : ℕ)
    (h : ∀ i ≤ k, ∀ j ∈ Act nm a b M ε A n0 f i, g (ctr a b (n0 + i) j) = f (ctr a b (n0 + i) j)) :
    P1 nm a b M ε A n0 g k = P1 nm a b M ε A n0 f k := by
  induction k with
  | zero =>
    have h0 := h 0 le_rfl
    have hz : (0 : Fin d → ℕ) ∈ Act nm a b M ε A n0 f 0 := by
      rw [Act_zero, mem_allCells]; intro k; show (0 : ℕ) < 2 ^ n0; positivity
    have e1 : g (ctr a b n0 0) = f (ctr a b n0 0) := h0 0 hz
    have e2 : (allCells n0).fold min (g (ctr a b n0 0)) (fun j => g (ctr a b n0 j)) =
        (allCells n0).fold min (f (ctr a b n0 0)) (fun j => f (ctr a b n0 j)) := by
      rw [e1]; exact Finset.fold_congr fun j hj => h0 j hj
    exact Prod.ext rfl e2
  | succ k ih =>
    have hP := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    exact P1_step2 hP (P1_step1 hP (h k (Nat.le_succ k))) (h (k + 1) le_rfl)

theorem Act_congr_lt {r : ℕ}
    (h : ∀ i < r, ∀ j ∈ Act nm a b M ε A n0 f i, g (ctr a b (n0 + i) j) = f (ctr a b (n0 + i) j)) :
    Act nm a b M ε A n0 g r = Act nm a b M ε A n0 f r := by
  cases r with
  | zero => rfl
  | succ k =>
    exact P1_step1 (P1_congr k fun i hi => h i (Nat.lt_succ_of_le hi)) (h k (Nat.lt_succ_self k))

/-- if g = f on the Phase 1 points of f, then Phases 1 and 2 are the same for g and f -/
theorem congr12 (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (hg : ∀ p ∈ phase1 nm a b M ε A n0 f, g p = f p) :
    (∀ k, P1 nm a b M ε A n0 g k = P1 nm a b M ε A n0 f k) ∧
    K1 nm a b M ε A n0 g = K1 nm a b M ε A n0 f ∧
    phase1 nm a b M ε A n0 g = phase1 nm a b M ε A n0 f ∧
    phase2 nm a b M ε A n0 T η CT g = phase2 nm a b M ε A n0 T η CT f := by
  have hc : ∀ k, ∀ j ∈ Act nm a b M ε A n0 f k,
      g (ctr a b (n0 + k) j) = f (ctr a b (n0 + k) j) := by
    intro k j hj
    by_cases hk : k < K1 nm a b M ε A n0 f
    · exact hg _ (mem_phase1.2 ⟨k, hk, j, hj, rfl⟩)
    · have := Act_empty_of_le (not_lt.1 hk) (Act_K1 (n0 := n0) (f := f) hab hd hM hε hA)
      rw [this] at hj; simp at hj
  have hP : ∀ k, P1 nm a b M ε A n0 g k = P1 nm a b M ε A n0 f k :=
    fun k => P1_congr k fun i _ => hc i
  have hAct : ∀ k, Act nm a b M ε A n0 g k = Act nm a b M ε A n0 f k :=
    fun k => congrArg Prod.fst (hP k)
  have hbet : ∀ k, bet nm a b M ε A n0 g k = bet nm a b M ε A n0 f k :=
    fun k => congrArg Prod.snd (hP k)
  have hK : K1 nm a b M ε A n0 g = K1 nm a b M ε A n0 f := by
    unfold K1; simp only [hAct]
  have hleaves : ∀ k, leaves nm a b M ε A n0 g k = leaves nm a b M ε A n0 f k := by
    intro k
    unfold leaves
    rw [hAct, hbet]
    refine Finset.filter_congr fun j hj => ?_
    have hj' := hc k j hj
    simp only [rho, hj']
  refine ⟨hP, hK, ?_, ?_⟩
  · unfold phase1; rw [hK]; simp only [hAct]
  · unfold phase2
    rw [hK, List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [hleaves, List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := hc k j (leaves_subset k (Finset.mem_toList.1 hj))
    rw [hbet]
    simp only [rho, hj']

/-- if g = f on the points of Phases 1–2 of f, then Phase 3 is the same -/
theorem congr3 (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (hg : ∀ p ∈ L12 nm a b M ε A n0 T η CT f, g p = f p) :
    L12 nm a b M ε A n0 T η CT g = L12 nm a b M ε A n0 T η CT f ∧
    phase3 nm a b M ε A n0 T η CT nstar g = phase3 nm a b M ε A n0 T η CT nstar f := by
  obtain ⟨-, -, h1, h2⟩ := congr12 (T := T) (η := η) (CT := CT) hab hd hM hε hA
    (fun p hp => hg p (by unfold L12; exact List.mem_append_left _ hp))
  have hL : L12 nm a b M ε A n0 T η CT g = L12 nm a b M ε A n0 T η CT f := by
    unfold L12; rw [h1, h2]
  have hβ : beta12 nm a b M ε A n0 T η CT g = beta12 nm a b M ε A n0 T η CT f := by
    unfold beta12; rw [hL]
    congr 1
    exact Set.image_congr fun p hp => hg p hp
  have hcov : coverOK nm a b M ε A n0 T η CT g ↔ coverOK nm a b M ε A n0 T η CT f := by
    unfold coverOK; rw [hL, hβ]
    constructor
    · intro h x hx
      obtain ⟨p, hp, hpx⟩ := h x hx
      exact ⟨p, hp, by rw [← hg p hp]; exact hpx⟩
    · intro h x hx
      obtain ⟨p, hp, hpx⟩ := h x hx
      exact ⟨p, hp, by rw [hg p hp]; exact hpx⟩
  refine ⟨hL, ?_⟩
  unfold phase3
  by_cases hc : coverOK nm a b M ε A n0 T η CT f
  · rw [if_pos hc, if_pos (hcov.2 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hcov.1 h))]

/-- if g = f on all evaluated points of f, the whole run and the output are the same -/
theorem congrAll (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (hg : ∀ p ∈ allPts nm a b M ε A n0 T η CT nstar f, g p = f p) :
    allPts nm a b M ε A n0 T η CT nstar g = allPts nm a b M ε A n0 T η CT nstar f ∧
    xhat nm a b M ε A n0 T η CT nstar g = xhat nm a b M ε A n0 T η CT nstar f := by
  obtain ⟨hL, h3⟩ := congr3 (nstar := nstar) hab hd hM hε hA
    (fun p hp => hg p (by unfold allPts; exact List.mem_append_left _ hp))
  have hall : allPts nm a b M ε A n0 T η CT nstar g = allPts nm a b M ε A n0 T η CT nstar f := by
    unfold allPts; rw [hL, h3]
  refine ⟨hall, ?_⟩
  unfold xhat; rw [hall, argmin_congr hg]

/-! ### the rounds of f itself -/

theorem rbatch_lt {r : ℕ} (hr : r < K1 nm a b M ε A n0 f) :
    rbatch nm a b M ε A n0 T η CT nstar r f = lvl nm a b M ε A n0 r f := by
  unfold rbatch; rw [if_pos (Act_ne_of_lt_K1 hr)]

theorem rbatch_of_empty {r : ℕ} (h : Act nm a b M ε A n0 g r = ∅) :
    rbatch nm a b M ε A n0 T η CT nstar r g =
      if r = K1 nm a b M ε A n0 g then phase2 nm a b M ε A n0 T η CT g
      else if r = K1 nm a b M ε A n0 g + 1 then phase3 nm a b M ε A n0 T η CT nstar g else [] := by
  unfold rbatch; rw [if_neg (not_not.2 h)]

theorem rbatch_K1 (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    rbatch nm a b M ε A n0 T η CT nstar (K1 nm a b M ε A n0 f) f = phase2 nm a b M ε A n0 T η CT f := by
  rw [rbatch_of_empty (Act_K1 hab hd hM hε hA), if_pos rfl]

theorem rbatch_K1_succ (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    rbatch nm a b M ε A n0 T η CT nstar (K1 nm a b M ε A n0 f + 1) f =
      phase3 nm a b M ε A n0 T η CT nstar f := by
  rw [rbatch_of_empty (Act_empty_succ (Act_K1 hab hd hM hε hA)), if_neg (by omega), if_pos rfl]

theorem rbatch_ge (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    {r : ℕ} (hr : K1 nm a b M ε A n0 f + 1 + 1 ≤ r) :
    rbatch nm a b M ε A n0 T η CT nstar r f = [] := by
  rw [rbatch_of_empty (Act_empty_of_le (by omega) (Act_K1 hab hd hM hε hA)),
    if_neg (by omega), if_neg (by omega)]

theorem lvl_ne_nil {k : ℕ} (hk : k < K1 nm a b M ε A n0 f) : lvl nm a b M ε A n0 k f ≠ [] := by
  intro h
  apply Act_ne_of_lt_K1 hk
  unfold lvl at h
  exact Finset.toList_eq_nil.1 (List.map_eq_nil_iff.1 h)

/-- Phase 2 is never empty -/
theorem phase2_ne_nil (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (hT : 0 < T) (hη : η < 1) (hCT : CT.Nonempty) : phase2 nm a b M ε A n0 T η CT f ≠ [] := by
  have hx : a ∈ Icc a b := ⟨le_rfl, fun k => (hab k).le⟩
  obtain ⟨k, hk, hj⟩ := exists_leaf (n0 := n0) (f := f) (M := M) (ε := ε) (A := A) hab hx
    (Act_K1 hab hd hM hε hA)
  have hρ : 0 < rho a b M ε f (n0 + k) (idx a b (n0 + k) a) (bet nm a b M ε A n0 f k) := by
    have := bet_le_ctr (leaves_subset k hj)
    unfold rho; apply div_pos _ hM; linarith
  have hlen : 0 < (leafPts a b T η CT (n0 + k) (idx a b (n0 + k) a)
      (rho a b M ε f (n0 + k) (idx a b (n0 + k) a) (bet nm a b M ε A n0 f k))).length := by
    rw [leafPts_length]
    exact Nat.mul_pos (Finset.prod_pos fun i _ => Nat.ceil_pos.2
      (div_pos (cside_pos hab _ _) (mul_pos hT (mul_pos (by linarith) hρ))))
      (Finset.card_pos.2 hCT)
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
  exact List.ne_nil_of_mem (mem_phase2.2 ⟨k, hk, _, hj, hp⟩)

/-- round r depends on f only through the values at the points of rounds < r -/
theorem rbatch_congr (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A)
    (r : ℕ) (H : ∀ s < r, ∀ p ∈ rbatch nm a b M ε A n0 T η CT nstar s f, g p = f p) :
    rbatch nm a b M ε A n0 T η CT nstar r g = rbatch nm a b M ε A n0 T η CT nstar r f := by
  by_cases hr : r < K1 nm a b M ε A n0 f
  · have hc : ∀ i < r, ∀ j ∈ Act nm a b M ε A n0 f i,
        g (ctr a b (n0 + i) j) = f (ctr a b (n0 + i) j) := by
      intro i hi j hj
      refine H i hi _ ?_
      rw [rbatch_lt (hi.trans hr)]
      show _ ∈ List.map _ _
      exact List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩
    have hAr : Act nm a b M ε A n0 g r = Act nm a b M ε A n0 f r := Act_congr_lt hc
    have hne := Act_ne_of_lt_K1 hr
    unfold rbatch
    rw [if_pos hne, if_pos (by rw [hAr]; exact hne)]
    unfold lvl; rw [hAr]
  · have hr' := not_lt.1 hr
    have hg1 : ∀ p ∈ phase1 nm a b M ε A n0 f, g p = f p := by
      intro p hp
      obtain ⟨k, hk, j, hj, rfl⟩ := mem_phase1.1 hp
      refine H k (lt_of_lt_of_le hk hr') _ ?_
      rw [rbatch_lt hk]
      show _ ∈ List.map _ _
      exact List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩
    obtain ⟨hP, hK, -, h2⟩ := congr12 (T := T) (η := η) (CT := CT) hab hd hM hε hA hg1
    have hEf : Act nm a b M ε A n0 f r = ∅ := Act_empty_of_le hr' (Act_K1 hab hd hM hε hA)
    have hEg : Act nm a b M ε A n0 g r = ∅ := by
      rw [show Act nm a b M ε A n0 g r = Act nm a b M ε A n0 f r from congrArg Prod.fst (hP r)]
      exact hEf
    rw [rbatch_of_empty hEg, rbatch_of_empty hEf, hK, h2]
    by_cases h1 : r = K1 nm a b M ε A n0 f + 1
    · have hg2 : ∀ p ∈ L12 nm a b M ε A n0 T η CT f, g p = f p := by
        intro p hp
        unfold L12 at hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hg1 p hp
        · refine H (K1 nm a b M ε A n0 f) (by omega) p ?_
          rw [rbatch_K1 hab hd hM hε hA]; exact hp
      rw [(congr3 (nstar := nstar) hab hd hM hε hA hg2).2]
    · simp only [if_neg h1]

/-- the rounds, in order, are exactly the list of evaluated points -/
theorem rounds_eq (hab : ∀ k, a k < b k) (hd : 1 ≤ d) (hM : 0 < M) (hε : 0 < ε) (hA : 0 < A) :
    (List.range (K1 nm a b M ε A n0 f + 1 + 1)).flatMap
      (fun s => rbatch nm a b M ε A n0 T η CT nstar s f) = allPts nm a b M ε A n0 T η CT nstar f := by
  have h1 : (List.range (K1 nm a b M ε A n0 f)).flatMap
      (fun s => rbatch nm a b M ε A n0 T η CT nstar s f) = phase1 nm a b M ε A n0 f := by
    unfold phase1
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    exact rbatch_lt (List.mem_range.1 hs)
  rw [List.range_succ, List.range_succ]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h1, rbatch_K1 hab hd hM hε hA, rbatch_K1_succ hab hd hM hε hA]
  simp [allPts, L12]

end Congr

end CoveringDensity
