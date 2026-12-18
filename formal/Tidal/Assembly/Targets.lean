import Tidal.Assembly.Race

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Deadline (Clear)
open Cluster (budget)

variable {δ d C σ c ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S}

def Prepares (N : Assembly δ d C σ u S) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ p : ℝ, 2 < p → ∃ U ⊆ N.changes a, MeasurableSet U ∧ RightFull U ∧
      ∀ w W : ℕ, ∀ L ≥ (0:ℝ), ∀ b B : ℝ, ∀ η > 0,
        ∀ᶠ ε in 𝓝[U] 0, N.Splits a ε ∧ Clear (u 0) C (Data.margin d) B η
          (Selection.record u l) (Selection.record u (N.rate a ε)) ε
          (budget (2*W+p) b ε) L w W

theorem Aligned.prepares (h : N.Aligned v) (hm : MeasurableSet S)
    (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u) : N.Prepares := by
  have hq (q : {q : ℚ // 2 < (q:ℝ)}) := Deadline.pieces q.2 hf hs hm
  filter_upwards [ae_restrict_mem hm,ae_all_iff.mpr hq] with l hl hh
  let a : S := ⟨l,hl⟩
  refine ⟨hl,fun p hp => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp
  obtain ⟨U,hU,hu,hf,hg⟩ := hh ⟨q,hq⟩ _ (h.full a).1 (h.full a).2.2
  refine ⟨U,hU,hu,hf,fun w W L hL b B η hη => ?_⟩
  have ht : (q:ℝ)+2*W < 2*W+p := by linarith
  filter_upwards [self_mem_nhdsWithin,
    hg.clear hq ht hL w b hU (N.model 0 a) B hη] with ε he hv
  have hi := hv.start (n := Budget.joint _ _) le_rfl
  obtain ⟨_,hn⟩ := hv.window _ hi ((Nat.sub_le ..).trans (min_le_right ..))
  exact ⟨h.splits (hU he) hn.bits hn.digits,hv⟩

/-- With the same tape, the length date can be read online with w
eras of warning, and the order one era earlier given the first date.
Both readings tolerate either choice of rounding in any fixed radix. -/
def Targets (N : Assembly δ d C σ u S) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ p : ℝ, 2 < p → ∃ U ⊆ N.changes a, MeasurableSet U ∧ RightFull U ∧
      ∀ w : ℕ, ∀ b : ℝ, ∀ᶠ ε in 𝓝[U] 0, N.Splits a ε ∧
        ∀ R : ℕ, 1 < R → ∀ round c (r : Rider (Data.first d)) (t : Rider (Data.second d))
        (f : Axes (N.west a r)) (g : Axes (N.series a t ε)) i k,
        let X := ((N.model c a).world ε).g
        Online.Decided R w round ε (budget (2*w+p) b ε)
          (f.signal X) (g.signal X) i k (N.positions a ε)

theorem Aligned.identify (h : N.Aligned v) (ht : N.Prepares) : N.Targets := by
  filter_upwards [ht] with l hl
  obtain ⟨hl,hh⟩ := hl
  refine ⟨hl,fun p hp => ?_⟩
  obtain ⟨U,hU,hu,hf,hg⟩ := hh p hp
  refine ⟨U,hU,hu,hf,fun w b => ?_⟩
  filter_upwards [self_mem_nhdsWithin,hg (w+1) w 0 le_rfl b 0 1 one_pos] with ε he hv
  refine ⟨hv.1,fun R hR round c r t f g i k => ?_⟩
  have hs := h.signals (hU he) c r t f g
  exact Online.decide_dates hv.2 hs.1 hs.2 hR round i k

end
end Tidal.Letter.Assembly
