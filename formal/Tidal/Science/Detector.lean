import Tidal.Science.Signal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Spectral

variable {A C x t r τ L : ℝ} {b : Logbook A C x} {g : Weaver.Metric}

namespace Axes
variable (f : Axes b) (g : Weaver.Metric)

/-- Both stopping rules below refer only to proper time and the
matrix in the chosen rest frame. -/
def region (τ L : ℝ) :=
  {r | r ∈ b.life ∧ ∃ k, IsScale (f.weyl g r) k ∧ L ≤ τ*k}

def stop (τ L : ℝ) : Instrument → ℝ
  | .curvature => sInf (f.region g τ L)
  | .proper => b.endTime - τ/L

def bits (r : ℝ) :=
  {u | u ∈ b.life ∧ u < r ∧ (f.signal g u).im = 0 ∧ 1 < (f.signal g u).re}

def hits (r : ℝ) :=
  {u | u ∈ b.life ∧ u < r ∧ (f.signal g u).im = 0 ∧ (f.signal g u).re < 0}

theorem at_age (ht : 0 ≤ t) : f.weyl g (b.age t) = f.matrix g t := by
  rw [weyl,b.at_age ht]

end Axes

namespace Actual
variable (p : Actual g b)
include p

theorem spectral (f : Axes b) (ht : 0 ≤ t) :
    IsScale (f.weyl g (b.age t)) (Cutoff.K b.a.o b.θ t) := by
  rw [f.at_age g ht]
  exact (p.axes f ht).2.1

theorem reached (f : Axes b) (hτ : 0 < τ) (hL : 0 < L) :
    IsLeast (f.region g τ L) (b.age (Cutoff.cutoff b.a.o b.θ τ L)) := by
  obtain ⟨hu,hh,_,he⟩ := b.track.stop_spec hτ hL
  have hu' := b.geodesic.zero.ge.trans hu
  refine ⟨⟨b.alive hu',_,p.spectral f hu',hh⟩,?_⟩
  rintro r ⟨hr,k,hk,h⟩
  obtain ⟨_,ht,rfl⟩ := b.calendar.surjOn hr
  rw [hk.unique (p.spectral f ht)] at h
  exact b.geodesic.strict.monotoneOn hu' ht
    (le_of_not_gt fun h' => (he _ (b.geodesic.zero.le.trans ht) h').not_ge h)

theorem exact_level (f : Axes b) (hτ : 0 < τ) (hL : 0 < L) {k : ℝ}
    (hk : IsScale (f.weyl g 0) k) (hi : τ*k ≤ L) :
    IsScale (f.weyl g (f.stop g τ L .curvature)) (L/τ) := by
  obtain ⟨hu,_,hh,_⟩ := b.track.stop_spec hτ hL
  rw [← b.age_zero] at hk
  rw [hk.unique (p.spectral f le_rfl)] at hi
  have he : L/τ = Cutoff.K b.a.o b.θ (Cutoff.cutoff b.a.o b.θ τ L) := by
    rw [div_eq_iff hτ.ne',mul_comm]
    exact (hh (by rwa [b.geodesic.zero])).symm
  rw [Axes.stop,(p.reached f hτ hL).csInf_eq,he]
  exact p.spectral f (b.geodesic.zero.ge.trans hu)

theorem stops (f : Axes b) (hτ : 0 < τ) (hL : 0 < L) (i : Instrument) :
    f.stop g τ L i < b.endTime ∧
    ∀ t ≥ 0, b.age t < f.stop g τ L i ↔ b.before τ L i t := by
  cases i with
  | proper =>
    refine ⟨sub_lt_self _ (div_pos hτ hL),fun t _ => ?_⟩
    exact lt_sub_comm
  | curvature =>
    rw [Axes.stop,(p.reached f hτ hL).csInf_eq]
    have ht := b.geodesic.zero.ge.trans (b.track.stop_spec hτ hL).1
    exact ⟨(b.alive ht).2,fun _ h => b.geodesic.strict.lt_iff_lt h ht⟩

/-- No dependence on the current orientation of the triad. -/
theorem real_axis (f : Axes b) (ht : 0 ≤ t) :
    (f.signal g (b.age t)).re = number b.a b.θ t ∧
    ((f.signal g (b.age t)).im = 0 ↔ (S (body b.a b.θ t)).im = 0) := by
  change (f.index g (b.parameter (b.age t))).re = _ ∧
    ((f.index g (b.parameter (b.age t))).im = 0 ↔ _)
  rw [b.at_age ht,(f.parts g ht).1,(f.parts g ht).2.2,p.sample ht]
  exact ⟨rfl,Iff.rfl⟩

omit p in
private theorem number_of {U : Set ℝ} {P : ℝ → Prop} {E : Frame.Polar → Prop}
    (hu : U ⊆ b.life)
    (h : ∀ t ≥ 0, b.age t ∈ U ↔ P t ∧ E (body b.a b.θ t)) :
    U.ncard = (Cutoff.times b.a b.θ P E).ncard := by
  have hi : Cutoff.times b.a b.θ P E ⊆ Ici 0 :=
    fun _ ht => b.geodesic.zero.ge.trans ht.1
  have he : U = b.age '' Cutoff.times b.a b.θ P E := by
    ext u
    constructor
    · intro ht
      obtain ⟨t,h₀,rfl⟩ := b.calendar.surjOn (hu ht)
      exact ⟨t,⟨b.geodesic.zero.le.trans h₀,(h t h₀).mp ht⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact (h t (hi ht)).mpr ht.2
  rw [he]
  exact (b.geodesic.strict.injOn.mono hi).ncard_image

theorem bit_count (f : Axes b) (hτ : 0 < τ) (hL : 0 < L) (i : Instrument) :
    let U := f.bits g (f.stop g τ L i)
    U.Finite ∧ U.ncard = b.visible τ L i := by
  obtain ⟨hl,he⟩ := p.stops f hτ hL i
  constructor
  · apply (p.finite f hl).subset
    rintro _ ⟨ha,hb,hc,hd⟩
    exact ⟨ha,hb.le,hc,.inr hd⟩
  refine number_of (P := b.before τ L i) (E := finish) (fun _ h => h.1) fun t ht => ?_
  simp only [Axes.bits,mem_ofPred,b.alive ht,true_and,he t ht,(p.real_axis f ht).1,
    (p.real_axis f ht).2]
  rfl

theorem passage_count (f : Axes b) (hτ : 0 < τ) (hL : 0 < L) :
    let U := f.hits g (f.stop g τ L .curvature)
    U.Finite ∧ (U.ncard:ℝ) = b.raw τ L := by
  obtain ⟨hl,he⟩ := p.stops f hτ hL .curvature
  constructor
  · apply (p.finite f hl).subset
    rintro _ ⟨ha,hb,hc,hd⟩
    exact ⟨ha,hb.le,hc,.inl hd⟩
  refine congrArg Nat.cast (number_of (P := b.before τ L .curvature) (E := passage)
    (fun _ h => h.1) fun t ht => ?_)
  simp only [Axes.hits,mem_ofPred,b.alive ht,true_and,he t ht,(p.real_axis f ht).1,
    (p.real_axis f ht).2]
  rfl

theorem original_count (f : Axes b) (hL : 0 < L) :
    ((f.hits g (f.stop g 1 L .curvature)).ncard:ℝ) = passages b L := by
  rw [(p.passage_count f one_pos hL).2]
  simp only [Logbook.raw,Logbook.before,Cutoff.cutoff,log_one,sub_zero,passages,Cutoff.passages]

end Actual

end
end Tidal.Letter
