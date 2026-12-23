import Mathlib

namespace CoveringDensity

structure RoundMethod (E : Type) where
  σ : Type
  init : σ
  batch : σ → List E
  update : σ → List ℝ → σ

namespace RoundMethod
variable {E : Type} (R : RoundMethod E) (f : E → ℝ)

/-- state after r rounds -/
def state : ℕ → R.σ
  | 0 => R.init
  | r + 1 => R.update (state r) ((R.batch (state r)).map f)

/-- history (all (point, value) pairs) after r rounds -/
def hist : ℕ → List (E × ℝ)
  | 0 => []
  | r + 1 => hist r ++ (R.batch (R.state f r)).map (fun x => (x, f x))

end RoundMethod

/-- run of a sequential method: history after n steps (frozen once it stops) -/
def seqHist {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) : ℕ → List (E × ℝ)
  | 0 => []
  | n + 1 => match next (seqHist next f n) with
    | none => seqHist next f n
    | some x => seqHist next f n ++ [(x, f x)]

/-! ### Helpers -/

theorem take_map_append' {α β : Type} (L : List α) (g : α → β) (h : List β) :
    (L.map g ++ h).take L.length = L.map g := by
  induction L <;> simp_all

theorem drop_map_append' {α β : Type} (L : List α) (g : α → β) (h : List β) :
    (L.map g ++ h).drop L.length = h := by
  induction L <;> simp_all

theorem take_length_map' {α β : Type} (L : List α) (g : α → β) :
    (L.map g).take L.length = L.map g := by
  induction L <;> simp_all

theorem map_snd_pair' {α : Type} (L : List α) (f : α → ℝ) :
    (L.map (fun x => (x, f x))).map Prod.snd = L.map f := by
  induction L <;> simp_all

theorem seqHist_succ_none {E : Type} (next : List (E × ℝ) → Option E) (f : E → ℝ) (n : ℕ)
    (h : next (seqHist next f n) = none) : seqHist next f (n + 1) = seqHist next f n := by
  simp [seqHist, h]

namespace RoundMethod

/-- Replay a history against the round method starting in state `s`:
returns the next query point of the round method, or `none` if it has stopped. -/
noncomputable def replay {E : Type} (R : RoundMethod E) (s : R.σ) (h : List (E × ℝ)) :
    Option E :=
  if _hL : R.batch s = [] then none
  else if _hh : h.length < (R.batch s).length then (R.batch s)[h.length]?
  else replay R (R.update s ((h.take (R.batch s).length).map Prod.snd))
    (h.drop (R.batch s).length)
termination_by h.length
decreasing_by
  have h1 := List.length_pos_of_ne_nil _hL
  have h2 : (List.drop (R.batch s).length h).length = h.length - (R.batch s).length :=
    List.length_drop ..
  omega

theorem replay_nil {E : Type} (R : RoundMethod E) (s : R.σ) (h : List (E × ℝ))
    (hL : R.batch s = []) : replay R s h = none := by
  rw [replay, dif_pos hL]

theorem replay_lt {E : Type} (R : RoundMethod E) (s : R.σ) (h : List (E × ℝ))
    (hL : R.batch s ≠ []) (hh : h.length < (R.batch s).length) :
    replay R s h = (R.batch s)[h.length]? := by
  rw [replay, dif_neg hL, dif_pos hh]

theorem replay_ge {E : Type} (R : RoundMethod E) (s : R.σ) (h : List (E × ℝ))
    (hL : R.batch s ≠ []) (hh : (R.batch s).length ≤ h.length) :
    replay R s h = replay R (R.update s ((h.take (R.batch s).length).map Prod.snd))
      (h.drop (R.batch s).length) := by
  rw [replay, dif_neg hL, dif_neg (by omega)]

theorem replay_step {E : Type} (R : RoundMethod E) (f : E → ℝ) (s : R.σ)
    (hL : R.batch s ≠ []) (h : List (E × ℝ)) :
    replay R s ((R.batch s).map (fun x => (x, f x)) ++ h) =
      replay R (R.update s ((R.batch s).map f)) h := by
  rw [replay_ge R s _ hL (by simp), take_map_append', drop_map_append', map_snd_pair']

end RoundMethod

namespace RoundMethod
variable {E : Type} (R : RoundMethod E)

noncomputable def toSeq : List (E × ℝ) → Option E := fun h => replay R R.init h

/-- Replaying the round history recovers the round states (as long as no earlier batch
was empty). -/
theorem hist_replay (f : E → ℝ) : ∀ r : ℕ, (∀ k < r, R.batch (R.state f k) ≠ []) →
    ∀ h : List (E × ℝ), replay R R.init (R.hist f r ++ h) = replay R (R.state f r) h := by
  intro r
  induction r with
  | zero => intro _ h; rfl
  | succ r ih =>
    intro hr h
    have e : R.hist f (r + 1) ++ h =
        R.hist f r ++ ((R.batch (R.state f r)).map (fun x => (x, f x)) ++ h) := by
      simp [hist, List.append_assoc]
    calc replay R R.init (R.hist f (r + 1) ++ h)
        = replay R R.init
            (R.hist f r ++ ((R.batch (R.state f r)).map (fun x => (x, f x)) ++ h)) := by
          rw [e]
      _ = replay R (R.state f r) ((R.batch (R.state f r)).map (fun x => (x, f x)) ++ h) :=
          ih (fun k hk => hr k (by omega)) _
      _ = replay R (R.update (R.state f r) ((R.batch (R.state f r)).map f)) h :=
          replay_step R f _ (hr r (by omega)) h
      _ = replay R (R.state f (r + 1)) h := rfl

/-- Once some earlier batch was empty, the replay answers `none`. -/
theorem replay_none_of_stopped (f : E → ℝ) : ∀ r : ℕ, ∀ h : List (E × ℝ),
    (∃ k < r, R.batch (R.state f k) = []) → replay R R.init (R.hist f r ++ h) = none := by
  intro r
  induction r with
  | zero =>
    rintro h ⟨k, hk, _⟩
    exact absurd hk (Nat.not_lt_zero _)
  | succ r ih =>
    rintro h ⟨k, hk, hkb⟩
    have e : R.hist f (r + 1) ++ h =
        R.hist f r ++ ((R.batch (R.state f r)).map (fun x => (x, f x)) ++ h) := by
      simp [hist, List.append_assoc]
    rw [e]
    by_cases hex : ∃ k < r, R.batch (R.state f k) = []
    · exact ih _ hex
    · push Not at hex
      have hkr : k = r := by
        by_contra hne
        exact hex k (by omega) hkb
      rw [hkr] at hkb
      rw [hist_replay R f r hex, replay_nil R _ _ hkb]

/-- Second half of the spec (unconditional). -/
theorem toSeq_none (f : E → ℝ) (r : ℕ) (hb : R.batch (R.state f r) = []) :
    R.toSeq (R.hist f r) = none := by
  show replay R R.init (R.hist f r) = none
  by_cases hex : ∃ k < r, R.batch (R.state f k) = []
  · have := replay_none_of_stopped R f r [] hex
    rwa [List.append_nil] at this
  · push Not at hex
    have := hist_replay R f r hex []
    rw [List.append_nil] at this
    rw [this, replay_nil R _ _ hb]

/-- First half of the spec, for every round `r` before which no batch was empty. -/
theorem seqHist_hist (f : E → ℝ) : ∀ r : ℕ, (∀ k < r, R.batch (R.state f k) ≠ []) →
    seqHist R.toSeq f (R.hist f r).length = R.hist f r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hr' : ∀ k < r, R.batch (R.state f k) ≠ [] := fun k hk => hr k (by omega)
    have inner : ∀ i, i ≤ (R.batch (R.state f r)).length →
        seqHist R.toSeq f ((R.hist f r).length + i) =
          R.hist f r ++ ((R.batch (R.state f r)).map (fun x => (x, f x))).take i := by
      intro i
      induction i with
      | zero => intro _; simpa using ih hr'
      | succ i ihi =>
        intro hi
        have hL0 : R.batch (R.state f r) ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hiL : i < (R.batch (R.state f r)).length := by omega
        have hlen : (((R.batch (R.state f r)).map (fun x => (x, f x))).take i).length = i := by
          rw [List.length_take, List.length_map]; omega
        have hq : R.toSeq (R.hist f r ++
            ((R.batch (R.state f r)).map (fun x => (x, f x))).take i) =
              some (R.batch (R.state f r))[i] := by
          show replay R R.init _ = _
          rw [hist_replay R f r hr', replay_lt R _ _ hL0 (by rw [hlen]; exact hiL), hlen]
          exact List.getElem?_eq_getElem hiL
        have ht : ((R.batch (R.state f r)).map (fun x => (x, f x))).take (i + 1) =
            ((R.batch (R.state f r)).map (fun x => (x, f x))).take i ++
              [((R.batch (R.state f r))[i], f (R.batch (R.state f r))[i])] := by
          simp [List.take_add_one,List.getElem?_eq_getElem hiL]
        rw [← Nat.add_assoc, seqHist, ihi (by omega), hq, ht]
        simp only [List.append_assoc]
    have hfull := inner (R.batch (R.state f r)).length le_rfl
    have hlen : (R.hist f (r + 1)).length =
        (R.hist f r).length + (R.batch (R.state f r)).length := by
      simp [hist]
    calc seqHist R.toSeq f (R.hist f (r + 1)).length
        = seqHist R.toSeq f ((R.hist f r).length + (R.batch (R.state f r)).length) := by
          rw [hlen]
      _ = R.hist f r ++ ((R.batch (R.state f r)).map (fun x => (x, f x))).take
            (R.batch (R.state f r)).length := hfull
      _ = R.hist f r ++ (R.batch (R.state f r)).map (fun x => (x, f x)) := by
          rw [take_length_map']
      _ = R.hist f (r + 1) := rfl

/-- Once a batch is empty and stopping is absorbing, the history is frozen. -/
theorem hist_frozen (f : E → ℝ)
    (hstop : ∀ k, R.batch (R.state f k) = [] → R.batch (R.state f (k + 1)) = [])
    (k : ℕ) (hk : R.batch (R.state f k) = []) :
    ∀ j, R.batch (R.state f (k + j)) = [] ∧ R.hist f (k + j) = R.hist f k := by
  intro j
  induction j with
  | zero => exact ⟨hk, rfl⟩
  | succ j ih =>
    refine ⟨hstop _ ih.1, ?_⟩
    show R.hist f (k + j) ++ (R.batch (R.state f (k + j))).map (fun x => (x, f x)) = R.hist f k
    rw [ih.1, ih.2]
    simp

/-- Main theorem. The hypothesis `hstop` (stopping is absorbing along the run) is
necessary: see `toSeq_spec_original_false` below. -/
theorem toSeq_spec (f : E → ℝ) (r : ℕ)
    (hstop : ∀ k, R.batch (R.state f k) = [] → R.batch (R.state f (k + 1)) = []) :
    seqHist R.toSeq f (R.hist f r).length = R.hist f r ∧
    (R.batch (R.state f r) = [] → R.toSeq (R.hist f r) = none) := by
  refine ⟨?_, toSeq_none R f r⟩
  by_cases hex : ∃ k < r, R.batch (R.state f k) = []
  · obtain ⟨k, hk, hkb⟩ := hex
    classical
    have hP : ∃ m, R.batch (R.state f m) = [] := ⟨k, hkb⟩
    have hk0 : R.batch (R.state f (Nat.find hP)) = [] := Nat.find_spec hP
    have hle : Nat.find hP ≤ r := le_of_lt (lt_of_le_of_lt (Nat.find_min' hP hkb) hk)
    have hmin : ∀ m < Nat.find hP, R.batch (R.state f m) ≠ [] :=
      fun m hm => Nat.find_min hP hm
    have hr : R.hist f r = R.hist f (Nat.find hP) := by
      have := (hist_frozen R f hstop _ hk0 (r - Nat.find hP)).2
      rwa [Nat.add_sub_of_le hle] at this
    rw [hr]
    exact seqHist_hist R f _ hmin
  · push Not at hex
    exact seqHist_hist R f r hex

/-! ### The statement without `hstop` is false, for every sequential method. -/

/-- Round method that stops in round 0 but would query again in round 1. -/
def cexR : RoundMethod Unit where
  σ := Bool
  init := false
  batch := fun b => if b then [()] else []
  update := fun _ _ => true

theorem toSeq_spec_original_false :
    ∀ next : List (Unit × ℝ) → Option Unit, ¬ ∀ r : ℕ,
      (seqHist next (fun _ => 0) (cexR.hist (fun _ => 0) r).length = cexR.hist (fun _ => 0) r ∧
      (cexR.batch (cexR.state (fun _ => 0) r) = [] → next (cexR.hist (fun _ => 0) r) = none)) := by
  intro next h
  have h0 : next [] = none := (h 0).2 rfl
  have h2 := (h 2).1
  have hl : (cexR.hist (fun _ => (0 : ℝ)) 2).length = 1 := rfl
  rw [hl] at h2
  have hs : seqHist next (fun _ => (0 : ℝ)) 1 = [] := seqHist_succ_none next _ 0 h0
  have := congrArg List.length (hs.symm.trans h2)
  rw [hl] at this
  simp at this

end RoundMethod
end CoveringDensity

