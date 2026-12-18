import Tidal.Bell.Freeze

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

variable {A C d x : ℝ} {R J : ℕ} {p : ℕ → ℝ}

/-- Before the displays become available to the calibrated observer,
every first answer is bounded by a base-dependent constant. -/
theorem Locked.bound (h : Locked R p A C d x J) (P : LocalRule) :
    ∃ K, ∀ y Z, Before x y Z → ∀ X Y i j, Tracked A C d x X i → Tracked A C d y Y j →
      ∀ a : ℕ, (a:ℝ) < Z → ∀ q, current R p P X Y i j a = some q →
        (∀ b < a, current R p P X Y i j b = none) → q.1 ≤ K := by
  have hh : ∃ N ≥ J, ∀ a ≥ J, fixed R p P x a ≠ none →
      ∃ b ≤ N, J ≤ b ∧ fixed R p P x b ≠ none := by
    by_cases he : ∃ b ≥ J, fixed R p P x b ≠ none
    · obtain ⟨b,hb,ht⟩ := he
      exact ⟨b,hb,fun _ _ _ => ⟨b,le_rfl,hb,ht⟩⟩
    exact ⟨J,le_rfl,fun a ha ht => (he ⟨a,ha,ht⟩).elim⟩
  obtain ⟨N,hN,ht⟩ := hh
  choose K hK using fun a => menu P R a (Grid.places R (p a)) x
  refine ⟨(Finset.range (N+1)).sup K,?_⟩
  intro y Z he X Y i j hx hy a ha q hq hs
  have hu : a ≤ N := by
    by_contra! hh
    have hj := hN.trans hh.le
    obtain ⟨b,hb,hb',hn⟩ := ht a hj (by rw [← h.same hx hy he ha hj P,hq]; simp)
    have hv := hb.trans_lt hh
    exact hn ((h.same hx hy he (Nat.cast_lt.mpr hv |>.trans ha) hb' P).symm.trans (hs _ hv))
  rw [hx.pair hy (he a ha).1] at hq
  exact (hK a _ (hx.inside a) _ (hy.inside a) q hq).trans
    (Finset.le_sup (f := K) (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)))

theorem Locked.late {δ d' σ l t : ℝ} {u : Flux.Base} {D : Set ℝ}
    (h : Locked R p A C d (Selection.record u l) J)
    (f : Family δ d' C σ l t u D) (P : LocalRule) :
    ∀ᶠ ε in 𝓝[D] 0, let x := Selection.record u l
      let y := phases u l D ε
      ∀ X Y i j, Tracked A C d x X i → Tracked A C d y Y j →
        ∀ a, current R p P X Y i j a = some (gap x y,Echo.splitAt x y) →
          (∀ b < a, current R p P X Y i j b = none) → 2*log (m ε) ≤ a := by
  obtain ⟨K,hK⟩ := h.bound P
  filter_upwards [before f,(later f 0).eventually (eventually_gt_atTop K)]
    with ε he ht
  intro x y X Y i j hx hy a ha hs
  by_contra! hh
  have hu := hK _ _ he _ _ _ _ hx hy a hh _ ha hs
  exact ht.not_ge ((Nat.sub_le _ 0).trans ((min_le_left ..).trans hu))

/-- A fixed change in offset buys all calibrated rounds up to the
deadline, even when the local instrument uses a varying precision. -/
theorem buys {δ d' σ l t : ℝ} {u : Flux.Base} {D : Set ℝ}
    (f : Family δ d' C σ l t u D) (w : ℕ) {c b : ℝ}
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) :
    ∀ᶠ ε in 𝓝[D] 0, ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ roundAt u l D w ε →
      p a ≤ Cluster.budget c (b+2*log (1/Entropy.h)+1) ε := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hp
  have ht := m_top.mono_left (nhdsWithin_mono 0 f.selection.law.positive)
  have hv := (tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hv.eventually (eventually_ge_atTop (J:ℝ)),
    (later f w).eventually (increasing c b),
    (difference f w c b).eventually_lt_const (lt_add_one _)] with ε he hm hh a ha hi
  refine ((hJ a (Nat.cast_le.mp (he.trans ha))).trans (hm _ hi)).trans ?_
  simp only [Cluster.budget] at hh ⊢
  linarith only [hh]

end
end Tidal.Bell
