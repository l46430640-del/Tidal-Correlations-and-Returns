import Tidal.Advance.Warnings

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! A detector confined to the negative real axis. The leading marker
has its own arrival time; its value and the spacing of consecutive
markers encode the entire bit and digit records. -/

variable {A C x r : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

def Axes.notice (f : Axes b) (g : Weaver.Metric) (r : ℝ) :=
  (f.signal g r).im = 0 ∧ (f.signal g r).re < -4

def Axes.steps (f : Axes b) (g : Weaver.Metric) (r s : ℝ) :=
  {t | t ∈ Ioc r s ∧ (f.signal g t).im = 0 ∧ (f.signal g t).re < 0}

namespace Logbook
variable (b : Logbook A C x)

def lead := b.pulse ∘ b.j

theorem pulses_strict : StrictMono b.pulse := by
  have ht (i) := b.geodesic.zero.ge.trans (b.w.begin i)
  exact fun i j hij =>
    b.geodesic.strict (ht i) (ht j) ((b.record.chronology b.chain b.track.full).1 hij)

theorem lead_strict : StrictMono b.lead := b.pulses_strict.comp b.chain.increasing

theorem lead_in (k : ℕ) : b.lead k ∈ b.life := b.hit_in _

theorem in_advance (k : ℕ) :
    b.lead k < b.beat k ∧ b.beat k < b.pulse (b.j k+1) := (b.paired_event k).2

end Logbook

namespace Actual
variable (h : Actual g b) (f : Axes b)
include h

theorem notice_all (hw : b.Warnings) (hr : r ∈ b.life) :
    f.notice g r ↔ ∃ k, r = b.lead k := by
  constructor
  · rintro ⟨hi,hl⟩
    obtain ⟨i,hm,rfl⟩ := (h.encounters f hr).2.mp ⟨hi,by linarith⟩
    rw [(h.real_axis f (b.geodesic.zero.ge.trans (b.w.begin i))).1] at hl
    obtain ⟨k,hk⟩ := marked b.chain ((hw i hm).1.mp hl)
    exact ⟨k,congrArg b.pulse hk⟩
  rintro ⟨k,rfl⟩
  have hi := (b.paired_event k).1
  refine ⟨((h.encounters f hr).2.mpr ⟨_,hi,rfl⟩).1,?_⟩
  rw [Logbook.lead,Logbook.pulse,Function.comp_apply,Function.comp_apply,
    (h.real_axis f (b.geodesic.zero.ge.trans (b.w.begin _))).1]
  exact (hw _ hi).1.mpr (b.chain.right k)

theorem earlier_bit (hw : b.Warnings) (k : ℕ) :
    b.word k = true ↔ (f.signal g (b.lead k)).re < -27 := by
  rw [Logbook.lead,Logbook.pulse,Function.comp_apply,Function.comp_apply,
    (h.real_axis f (b.geodesic.zero.ge.trans (b.w.begin _))).1]
  exact decide_eq_true_iff.trans <| ((b.record.read b.chain b.track.full k).trans (b.chain.bits k).symm).trans
    (hw _ (b.paired_event k).1).2.1.symm

theorem earlier_digits (k : ℕ) :
    (f.steps g (b.lead k) (b.lead (k+1))).ncard = b.length k := by
  have he : f.steps g (b.lead k) (b.lead (k+1)) =
      b.pulse '' (↑(Finset.Ioc (b.j k) (b.j (k+1))) : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨ht,hs⟩
      have hr : t ∈ b.life :=
        ⟨(b.lead_in k).1.trans ht.1.le,ht.2.trans_lt (b.lead_in (k+1)).2⟩
      obtain ⟨i,_,rfl⟩ := (h.encounters f hr).2.mp hs
      exact ⟨i,Finset.mem_Ioc.mpr ⟨b.pulses_strict.lt_iff_lt.mp ht.1,
        b.pulses_strict.le_iff_le.mp ht.2⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
    exact ⟨⟨b.pulses_strict hl,b.pulses_strict.monotone hu⟩,
      (h.encounters f (b.hit_in i)).2.mpr ⟨_,(b.paired_event k).1.trans hl.le,rfl⟩⟩
  rw [he,b.pulses_strict.injective.injOn.ncard_image,Set.ncard_coe_finset,b.digits]
  exact (b.record.lengths b.chain b.track.full k).1

end Actual

end
end Tidal.Letter
