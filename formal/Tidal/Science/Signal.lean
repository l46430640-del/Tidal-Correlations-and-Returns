import Tidal.Science.Ages

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Gauge

variable {A C x t r : ℝ} {b : Logbook A C x} {g : Weaver.Metric}

/-- The actual Weyl matrix and speciality index as functions of
the observer's elapsed proper time on [0,endTime). -/
def Axes.weyl (f : Axes b) (g : Weaver.Metric) (r : ℝ) := f.matrix g (b.parameter r)
def Axes.signal (f : Axes b) (g : Weaver.Metric) (r : ℝ) := special (f.weyl g r)

theorem Axes.hand (f : Axes b) (ht : 0 < t) :
    orientation (f.e t) = orientation (f.e 1) := by
  let _ : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hc : IsLocallyConstant (fun u : Ioi (0:ℝ) => orientation (f.e u)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    have hp : (0:ℝ) < u := u.2
    have ho : ∀ᶠ s in 𝓝 (u:ℝ), Ortho (f.e s) :=
      (lt_mem_nhds hp).mono fun _ h => f.ortho _ h.le
    exact continuous_subtype_val.continuousAt.eventually (orientation_near ho (f.cont _ hp))
  exact hc.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨1,mem_Ioi.mpr one_pos⟩

namespace Actual
variable (p : Actual g b)
include p

theorem encounters (f : Axes b) (hr : r ∈ b.life) :
    (((f.signal g r).im = 0 ∧ 1 < (f.signal g r).re) ↔ ∃ k, r = b.age (b.w.bit k)) ∧
    (((f.signal g r).im = 0 ∧ (f.signal g r).re < 0) ↔
      ∃ i, b.w.initial ≤ i ∧ r = b.age (b.w.hit i)) := by
  have hh (t : ℝ) (ht : 0 ≤ t) : b.parameter r = t ↔ r = b.age t :=
    ⟨fun h => (b.time hr).2.symm.trans (congrArg _ h),fun h => h.symm ▸ b.at_age ht⟩
  change (((f.index g (b.parameter r)).im = 0 ∧ 1 < (f.index g (b.parameter r)).re) ↔ _) ∧
    (((f.index g (b.parameter r)).im = 0 ∧ (f.index g (b.parameter r)).re < 0) ↔ _)
  rw [(p.cuts f (b.time hr).1).1,(p.cuts f (b.time hr).1).2]
  exact ⟨exists_congr fun k => hh _ (b.bit_pos k).le,
    exists_congr fun i => and_congr_right fun _ => hh _ (b.geodesic.zero.ge.trans (b.w.begin i))⟩

/-- Every compact initial time interval contains finitely many
crossings, with both cuts counted. -/
theorem finite (f : Axes b) (hr : r < b.endTime) :
    {u | u ∈ b.life ∧ u ≤ r ∧ Spectral.Outside (f.signal g u)}.Finite := by
  have finite (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
      {u | u ≤ r ∧ ∃ i, u = b.age (t i)}.Finite := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((b.ages.comp ht).eventually_const_lt hr)
    apply ((finite_lt_nat N).image (b.age ∘ t)).subset
    rintro _ ⟨h,i,rfl⟩
    exact ⟨i,lt_of_not_ge (fun hi => (hN i hi).not_ge h),rfl⟩
  apply ((finite _ b.hit_top).union (finite _ b.bit_top)).subset
  rintro u ⟨hu,hle,hz,h|h⟩
  · obtain ⟨i,_,hi⟩ := (p.encounters f hu).2.mp ⟨hz,h⟩
    exact .inl ⟨hle,i,hi⟩
  exact .inr ⟨hle,(p.encounters f hu).1.mp ⟨hz,h⟩⟩

/-- A negative-axis event can be exactly on the initial slice. Its
right derivative is nonzero even without matching the initial axes
to the limiting orientation of later frames. -/
theorem from_start (f : Axes b) (ht : 0 ≤ t) (hz : Spectral.Outside (f.index g t)) :
    ∃ d ≠ 0, HasDerivWithinAt (fun u => (f.index g u).im) d (Ici 0) t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    obtain ⟨i,hi⟩ := Pulse.cover (b.track.launch.trans b.geodesic.zero).le
    unfold Spectral.Outside at hz
    rw [(f.parts g le_rfl).1,(f.parts g le_rfl).2.2,p.sample le_rfl] at hz
    obtain ⟨d,hd,h⟩ := (b.track.full i).transverse hi
      (hz.2.imp (And.intro hz.1) (And.intro hz.1))
    have hn : orientation (f.e 1) ≠ 0 := by
      rcases dichotomy (f.ortho 1 zero_le_one) with ha|ha <;> rw [ha] <;> norm_num
    have hh (u : ℝ) (hu : 0 ≤ u) :
        (f.index g u).im = orientation (f.e 1)*(S (body b.a b.θ u)).im := by
      rw [(f.parts g hu).2.1,p.sample hu]
      rcases hu.eq_or_lt with h'|h'
      · rw [← h',hz.1,mul_zero,mul_zero]
      rw [f.hand h']
    exact ⟨_,mul_ne_zero hn hd,(h.const_mul _).hasDerivWithinAt.congr hh (hh _ le_rfl)⟩
  obtain ⟨_,hd,hh⟩ := p.oriented f he hz
  exact ⟨_,hd,hh.hasDerivWithinAt⟩

theorem transversality (f : Axes b) (hr : r ∈ b.life) (hz : Spectral.Outside (f.signal g r)) :
    ∃ d ≠ 0, HasDerivWithinAt (fun u => (f.signal g u).im) d b.life r := by
  obtain ⟨d,hd,hh⟩ := p.from_start f (b.time hr).1 hz
  obtain ⟨v,hv,hv'⟩ := b.change hr
  exact ⟨_,mul_ne_zero hv.ne' hd,hh.scomp r hv' (fun _ h => (b.time h).1)⟩

end Actual

end
end Tidal.Letter
