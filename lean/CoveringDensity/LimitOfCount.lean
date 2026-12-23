import CoveringDensity.MethodRun

/-! # The main theorem, with the count `MethodCountBound` as an explicit hypothesis

`main_of_count` is the statement to compare with the paper. It mentions only `seqHist`, `ndist`, `nu`
(and Mathlib notions). -/

open MeasureTheory Set Filter Topology

namespace CoveringDensity

theorem ev_of_small {P : ℝ → Prop} {ε0 : ℝ} (h0 : 0 < ε0) (h : ∀ ε, 0 < ε → ε < ε0 → P ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := by
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds h0)] with ε hε
  exact h ε hε.1 hε.2

/-- squeeze: (1−δ)νJ − 1 ≤ z ≤ (1+δ)νJ eventually for every δ, and J → ∞, give z/J → ν -/
theorem ratio_tendsto {l : Filter ℝ} {z J : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν) (hJ : Tendsto J l atTop)
    (hlow : ∀ δ > 0, ∀ᶠ ε in l, (1 - δ) * ν * J ε ≤ z ε + 1)
    (hup : ∀ δ > 0, ∀ᶠ ε in l, z ε ≤ (1 + δ) * ν * J ε) :
    Tendsto (fun ε => z ε / J ε) l (𝓝 ν) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun c hc => ?_⟩
  · have hδ : 0 < (ν - a) / (2 * ν) := div_pos (by linarith) (by linarith)
    filter_upwards [hlow _ hδ, hJ.eventually (eventually_gt_atTop (2 / (ν - a))),
      hJ.eventually (eventually_gt_atTop 0)] with ε h1 h2 h3
    rw [lt_div_iff₀ h3]
    have e : (1 - (ν - a) / (2 * ν)) * ν = (ν + a) / 2 := by
      have := hν.ne'
      field_simp
      ring
    rw [e] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    nlinarith
  · have hδ : 0 < (c - ν) / (2 * ν) := div_pos (by linarith) (by linarith)
    filter_upwards [hup _ hδ, hJ.eventually (eventually_gt_atTop 0)] with ε h1 h3
    rw [div_lt_iff₀ h3]
    have e : (1 + (c - ν) / (2 * ν)) * ν = (ν + c) / 2 := by
      have := hν.ne'
      field_simp
      ring
    rw [e] at h1
    nlinarith [mul_pos (sub_pos.2 hc) h3]

section PartC
open scoped Classical
variable {d : ℕ} {nm : BoxNorm d} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {M K : ℝ}

/-- J_ε → ∞ as ε → 0+ -/
theorem Hyp.J_tendsto (h : Hyp nm a b f M K) :
    Tendsto (fun ε => Jint a b f M ε) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, ε1, hε1, H⟩ := h.J_lower
  refine tendsto_atTop.2 fun B => ?_
  have hcont : Tendsto (fun ε : ℝ => (Real.sqrt ε) ^ d) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => (Real.sqrt ε) ^ d) (𝓝 0) (𝓝 ((Real.sqrt 0) ^ d)) :=
      (Real.continuous_sqrt.pow d).tendsto 0
    rw [Real.sqrt_zero, zero_pow (by have := h.hd; omega)] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hm : (0 : ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpos : 0 < c / max B 1 := div_pos hc hm
  filter_upwards [hcont.eventually (gt_mem_nhds hpos),
    ev_of_small hε1 (fun ε h0 h1 => H ε h0 h1.le), self_mem_nhdsWithin] with ε h1 h2 h3
  have hs : 0 < (Real.sqrt ε) ^ d := pow_pos (Real.sqrt_pos.2 h3) d
  rw [lt_div_iff₀ hm] at h1
  have hB : B ≤ max B 1 := le_max_left _ _
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt hB) hs
  linarith

/-- the cardinalities of the finite sets S ⊂ D for which some x̂ ∈ D has property (G) -/
def Qset (nm : BoxNorm d) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε : ℝ) : Set ℕ :=
  {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧ S.card = m ∧
    ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
      (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε}

/-- N_f(ε): the least |S| over all finite S ⊂ D and x̂ ∈ D with (G) -/
noncomputable def minQ (nm : BoxNorm d) (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M ε : ℝ) : ℕ :=
  sInf (Qset nm a b f M ε)

theorem S0_mem (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) : (pts nm a b M ε f).toFinset.card ∈ Qset nm a b f M ε :=
  ⟨(pts nm a b M ε f).toFinset,
    fun x hx => pts_subset hab M ε f x (List.mem_toFinset.1 (Finset.mem_coe.1 hx)), rfl,
    ret nm a b M ε f, pts_subset hab M ε f _ (ret_spec hd hab hM hε f).1,
    fun u hu hs => method_guarantee hd hab hM hε f u hu
      (fun p hp => hs p (List.mem_toFinset.2 hp))⟩

theorem minQ_le (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) : minQ nm a b f M ε ≤ (pts nm a b M ε f).length :=
  (Nat.sInf_le (S0_mem hd hab hM hε f)).trans (List.toFinset_card_le _)

theorem minQ_lower (h : Hyp nm a b f M K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - δ) * nu nm * Jint a b f M ε ≤ (minQ nm a b f M ε : ℝ) + 1 := by
  obtain ⟨ε0, hε0, H⟩ := lower_bound nm h.hd a b h.hab f M K h.hM h.hK h.diff h.lip h.grad h.argmin δ hδ
  refine ev_of_small hε0 fun ε hε hlt => ?_
  obtain ⟨S, hS, hcard, xh, hxh, hG⟩ :=
    (Nat.sInf_mem ⟨_, S0_mem h.hd h.hab h.hM hε f⟩ : minQ nm a b f M ε ∈ Qset nm a b f M ε)
  have := H ε hε hlt S hS xh hxh hG
  rw [hcard] at this
  exact this

/-- (i): for EVERY f the run stops after `(pts nm a b M ε f).length` queries, all in D, the output is
a queried point with the least value, and it satisfies (G) -/
theorem main_method (hd : 1 ≤ d) (hab : ∀ k, a k < b k) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (f : (Fin d → ℝ) → ℝ) :
    (∀ i < (pts nm a b M ε f).length, (next nm a b M ε (seqHist (next nm a b M ε) f i)).isSome) ∧
    next nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length) = none ∧
    (seqHist (next nm a b M ε) f (pts nm a b M ε f).length).length = (pts nm a b M ε f).length ∧
    (∀ p ∈ seqHist (next nm a b M ε) f (pts nm a b M ε f).length, p.1 ∈ Icc a b) ∧
    (∃ p ∈ seqHist (next nm a b M ε) f (pts nm a b M ε f).length,
      p.1 = output nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length) ∧
      ∀ q ∈ seqHist (next nm a b M ε) f (pts nm a b M ε f).length, p.2 ≤ q.2) ∧
    ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
      (∀ p ∈ seqHist (next nm a b M ε) f (pts nm a b M ε f).length, u p.1 = f p.1) →
      ∀ y ∈ Icc a b,
        u (output nm a b M ε (seqHist (next nm a b M ε) f (pts nm a b M ε f).length)) - u y ≤ ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := method_run hd hab hM hε f
  refine ⟨h1, h2, by rw [h3, List.length_map], ?_, ?_, ?_⟩
  · intro p hp
    rw [h3] at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact h4 x hx
  · refine ⟨(ret nm a b M ε f, f (ret nm a b M ε f)), ?_, h5.symm, ?_⟩
    · rw [h3]; exact List.mem_map.2 ⟨_, h6, rfl⟩
    · intro q hq
      rw [h3] at hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      exact h7 x hx
  · intro u hu huf y hy
    rw [h5]
    refine method_guarantee hd hab hM hε f u hu (fun p hp => ?_) y hy
    exact huf (p, f p) (by rw [h3]; exact List.mem_map.2 ⟨p, hp, rfl⟩)

/-- (ii): the exact asymptotics of the number of queries and of the optimal number -/
theorem main_limits (hcount : MethodCountBound) (h : Hyp nm a b f M K) :
    Tendsto (fun ε => ((pts nm a b M ε f).length : ℝ) / Jint a b f M ε) (𝓝[>] 0) (𝓝 (nu nm)) ∧
    Tendsto (fun ε => (minQ nm a b f M ε : ℝ) / Jint a b f M ε) (𝓝[>] 0) (𝓝 (nu nm)) ∧
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
      ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
        (S.card : ℝ) ≤ (1 + δ) * nu nm * Jint a b f M ε ∧
        S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * ndist nm x s) '' Icc a b) ≤ ε := by
  have hν := nu_pos nm
  have hJ := h.J_tendsto
  have hup : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((pts nm a b M ε f).length : ℝ) ≤ (1 + δ) * nu nm * Jint a b f M ε := by
    intro δ hδ
    obtain ⟨ε0, h0, H⟩ := hcount d nm a b f M K h δ hδ
    exact ev_of_small h0 H
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (minQ nm a b f M ε : ℝ) ≤ ((pts nm a b M ε f).length : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact_mod_cast minQ_le h.hd h.hab h.hM hε f
  refine ⟨ratio_tendsto (z := fun ε => ((pts nm a b M ε f).length : ℝ))
      (J := fun ε => Jint a b f M ε) hν hJ (fun δ hδ => ?_) hup,
    ratio_tendsto (z := fun ε => (minQ nm a b f M ε : ℝ)) (J := fun ε => Jint a b f M ε) hν hJ
      (fun δ hδ => minQ_lower h hδ) (fun δ hδ => ?_), ?_⟩
  · filter_upwards [minQ_lower h hδ, hle] with ε h1 h2
    linarith
  · filter_upwards [hup δ hδ, hle] with ε h1 h2
    linarith
  · intro δ hδ
    obtain ⟨ε0, h0, H⟩ := hcount d nm a b f M K h δ hδ
    refine ⟨ε0, h0, fun ε hε hlt => ?_⟩
    have hr := ret_spec (nm := nm) h.hd h.hab h.hM hε f
    have hmem : ret nm a b M ε f ∈ (pts nm a b M ε f).toFinset := List.mem_toFinset.2 hr.1
    refine ⟨(pts nm a b M ε f).toFinset, ⟨_, hmem⟩, ?_, ?_, ?_⟩
    · exact fun x hx => pts_subset h.hab M ε f x (List.mem_toFinset.1 (Finset.mem_coe.1 hx))
    · have hc : (((pts nm a b M ε f).toFinset.card : ℕ) : ℝ) ≤ ((pts nm a b M ε f).length : ℝ) := by
        exact_mod_cast List.toFinset_card_le _
      exact hc.trans (H ε hε hlt)
    · have h1 : Finset.inf' (pts nm a b M ε f).toFinset ⟨_, hmem⟩ f ≤ f (ret nm a b M ε f) :=
        Finset.inf'_le f hmem
      have h2 : f (ret nm a b M ε f) - ε ≤ sInf ((fun x => Finset.sup' (pts nm a b M ε f).toFinset
          ⟨_, hmem⟩ fun s => f s - M * ndist nm x s) '' Icc a b) := by
        refine le_csInf (h.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨p, hp, hpx⟩ := pts_cover h.hd h.hab h.hM hε f x hx
        have h3 : f (ret nm a b M ε f) - ε ≤ f p - M * ndist nm x p := by linarith
        exact h3.trans (Finset.le_sup' (fun s => f s - M * ndist nm x s) (List.mem_toFinset.2 hp))
      linarith

end PartC

/-- **Main theorem, with the count `hcount : MethodCountBound` as a hypothesis.**

D = Icc a b, `ndist nm x y = nm.N (x - y)` is the distance of the norm `nm`, ν = `nu nm`. `seqHist nxt f i` is the list of (point, value) pairs
after i steps of the sequential method `nxt` on f (`nxt` maps this list to the next query point,
`none` = stop).

There are methods (nxt ε, out ε), fixed before f, and their numbers of queries n f ε, such that
(i) for every ε > 0 and EVERY f (in particular every M-Lipschitz f): the run makes exactly n f ε
queries and stops, all queries lie in D, the output is a queried point with the least value, and
every u that is M-Lipschitz on D and agrees with f at the queried points has
u(output) − u(y) ≤ ε on D (property (G));
(ii) for every f as in `lower_bound`: n f ε / J_ε → ν and N_f(ε) / J_ε → ν as ε → 0+, where
J_ε = ∫_D ((f − min_D f + ε)/M)^(−d) and N_f(ε) is the least |S| over finite S ⊂ D admitting
x̂ ∈ D with (G); and for every δ > 0 and small ε there is a finite S ⊂ D with |S| ≤ (1+δ) ν J_ε and
min_S f − min_{x∈D} max_{s∈S} (f(s) − M ndist(x,s)) ≤ ε. -/
theorem main_of_count (hcount : MethodCountBound) {d : ℕ} {nm : BoxNorm d} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, a k < b k) (M : ℝ) (hM : 0 < M) :
    ∃ (nxt : ℝ → List ((Fin d → ℝ) × ℝ) → Option (Fin d → ℝ))
      (out : ℝ → List ((Fin d → ℝ) × ℝ) → (Fin d → ℝ))
      (n : ((Fin d → ℝ) → ℝ) → ℝ → ℕ),
      (∀ ε > 0, ∀ f : (Fin d → ℝ) → ℝ,
        (∀ i < n f ε, (nxt ε (seqHist (nxt ε) f i)).isSome) ∧
        nxt ε (seqHist (nxt ε) f (n f ε)) = none ∧
        (seqHist (nxt ε) f (n f ε)).length = n f ε ∧
        (∀ p ∈ seqHist (nxt ε) f (n f ε), p.1 ∈ Icc a b) ∧
        (∃ p ∈ seqHist (nxt ε) f (n f ε), p.1 = out ε (seqHist (nxt ε) f (n f ε)) ∧
          ∀ q ∈ seqHist (nxt ε) f (n f ε), p.2 ≤ q.2) ∧
        ∀ u : (Fin d → ℝ) → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
          (∀ p ∈ seqHist (nxt ε) f (n f ε), u p.1 = f p.1) →
          ∀ y ∈ Icc a b, u (out ε (seqHist (nxt ε) f (n f ε))) - u y ≤ ε) ∧
      (∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
        (∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ DifferentiableOn ℝ f U) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * ndist nm x y) →
        (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v : Fin d → ℝ,
          |fderiv ℝ f x v - fderiv ℝ f y v| ≤ K * ndist nm x y * nm.N v) →
        (∀ x ∈ Icc a b, (∀ y ∈ Icc a b, f x ≤ f y) → x ∈ interior (Icc a b)) →
        Tendsto (fun ε => (n f ε : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu nm)) ∧
        Tendsto (fun ε =>
            ((sInf {m : ℕ | ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
              S.card = m ∧ ∃ xh ∈ Icc a b, ∀ u : (Fin d → ℝ) → ℝ,
                (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ M * ndist nm x y) →
                (∀ s ∈ S, u s = f s) → ∀ y ∈ Icc a b, u xh - u y ≤ ε} : ℕ) : ℝ) /
            ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹)
          (𝓝[>] 0) (𝓝 (nu nm)) ∧
        ∀ δ > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
          ∃ (S : Finset (Fin d → ℝ)) (hS : S.Nonempty), (S : Set (Fin d → ℝ)) ⊆ Icc a b ∧
            (S.card : ℝ) ≤
              (1 + δ) * nu nm * ∫ y in Icc a b, (((f y - sInf (f '' Icc a b) + ε) / M) ^ d)⁻¹ ∧
            S.inf' hS f - sInf ((fun x => S.sup' hS fun s => f s - M * ndist nm x s) '' Icc a b) ≤ ε) :=
  ⟨fun ε => next nm a b M ε, fun ε => output nm a b M ε, fun f ε => (pts nm a b M ε f).length,
    fun _ hε f => main_method hd hab hM hε f,
    fun _ _ hK hdiff hlip hgrad hint =>
      main_limits hcount ⟨hd, hab, hM, hK, hdiff, hlip, hgrad, hint⟩⟩

end CoveringDensity

