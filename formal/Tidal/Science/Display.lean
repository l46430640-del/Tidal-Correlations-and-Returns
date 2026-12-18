import Tidal.Science.Detector
import Tidal.Science.Frequency
import Tidal.Science.Principal
import Tidal.Science.Resolution

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {A C x t : ℝ} {b : Logbook A C x} {g : Weaver.Metric}

namespace Logbook
variable (b : Logbook A C x)

def beat := b.age ∘ b.w.bit
def pulse := b.age ∘ b.w.hit

theorem beat_in (k : ℕ) : b.beat k ∈ b.life := b.alive (b.bit_pos k).le

theorem hit_in (j : ℕ) : b.pulse j ∈ b.life :=
  b.alive (b.geodesic.zero.ge.trans (b.w.begin j))

theorem paired_event (k : ℕ) :
    b.w.initial ≤ b.j k ∧ b.pulse (b.j k) < b.beat k ∧ b.beat k < b.pulse (b.j k+1) := by
  have h := (b.record.chronology b.chain b.track.full).2.2 k
  have hn (i : ℕ) := b.geodesic.zero.ge.trans (b.w.begin i)
  exact ⟨by have := first_two b.chain k; have := b.w.partialHit; omega,
    b.geodesic.strict (hn _) (b.bit_pos _).le h.1,b.geodesic.strict (b.bit_pos _).le (hn _) h.2⟩

end Logbook

def Axes.era (f : Axes b) (g : Weaver.Metric) (k : ℕ) :=
  {r | r ∈ Ioo (b.beat k) (b.beat (k+1)) ∧ (f.signal g r).im = 0 ∧ (f.signal g r).re < 0}

namespace Actual
variable (p : Actual g b)
include p

theorem interval (f : Axes b) (k : ℕ) :
    f.era g k = b.age '' b.events k := by
  have hi := (b.bit_pos k).le
  have hu := (b.bit_pos (k+1)).le
  have hh (u : ℝ) (h : 0 ≤ u) : b.age u ∈ f.era g k ↔ u ∈ b.events k := by
    simp only [Axes.era,Logbook.beat,Function.comp_apply,mem_ofPred,mem_Ioo,
      (p.real_axis f h).1,(p.real_axis f h).2]
    rw [show b.age (b.w.bit k) < b.age u ↔ _ from b.geodesic.strict.lt_iff_lt hi h,
      show b.age u < b.age (b.w.bit (k+1)) ↔ _ from b.geodesic.strict.lt_iff_lt h hu]
    rfl
  ext r
  constructor
  · intro h
    have hr : r ∈ b.life :=
      ⟨(b.beat_in k).1.trans h.1.1.le,h.1.2.trans (b.beat_in (k+1)).2⟩
    obtain ⟨t,ht,rfl⟩ := b.calendar.surjOn hr
    exact ⟨t,(hh t ht).mp h,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact (hh _ (hi.trans ht.1.1.le)).mpr ht

theorem labels (f : Axes b) (k : ℕ) :
    (b.word k = true ↔ 27/2 < (f.signal g (b.beat k)).re) ∧
    b.rank k = Instant.U (f.weyl g (b.beat k)) ∧
    b.length k = (f.era g k).ncard ∧
    (b.picked k ↔ ∃ u ∈ f.era g k, Spectral.recover (f.signal g u) ∈ Ioo (5/2:ℝ) 3) := by
  have he (t) (ht : t ∈ b.events k) := (b.bit_pos k).le.trans ht.1.1.le
  have h : b.events k ⊆ Ici 0 := fun t ht => he t ht
  rw [p.interval f k,(b.calendar.injOn.mono h).ncard_image]
  refine ⟨?_,?_,rfl,?_⟩
  · rw [Logbook.beat,Function.comp_apply,(p.real_axis f (b.bit_pos k).le).1]
    exact decide_eq_true_iff
  · change b.rank k = Ranks.rank (Ranks.decode (f.signal g (b.age (b.w.bit k))).re)
    rw [(p.real_axis f (b.bit_pos k).le).1]
    rfl
  have hh (u : ℝ) (hu : u ∈ b.events k) :
      Spectral.recover (f.signal g (b.age u)) = Spectral.recover (Tides.S (body b.a b.θ u)) := by
    simp only [Spectral.recover,(p.real_axis f (he u hu)).1,number]
  constructor
  · rintro ⟨u,hu,hp⟩
    exact ⟨b.age u,mem_image_of_mem _ hu,by rwa [hh u hu]⟩
  rintro ⟨_,⟨u,hu,rfl⟩,hp⟩
  exact ⟨u,hu,by rwa [hh u hu] at hp⟩

theorem calibration (f : Axes b) :
    Tendsto (fun k => -(f.signal g (b.pulse (b.j k))).re/(f.signal g (b.beat k)).re -
      ((2:ℝ)^b.rank k)^2) atTop (𝓝 0) ∧
    Tendsto (fun k => (f.signal g (b.pulse (b.j k))).re - Pencil.hit ((1+gaussMap^[k] x)^2))
      atTop (𝓝 0) ∧
    Tendsto (fun k => (f.signal g (b.beat k)).re - Ranks.height (gaussMap^[k] x))
      atTop (𝓝 0) := by
  have hp (j) := (p.real_axis f (b.geodesic.zero.ge.trans (b.w.begin j))).1
  have hb (k) := (p.real_axis f (b.bit_pos k).le).1
  have he (k) : (2:ℝ)^b.rank k = 1+estimate b.a b.θ b.w k :=
    sub_eq_iff_eq_add'.mp (estimate_rank b.record k)
  simp only [Logbook.pulse,Logbook.beat,Function.comp_apply,hp,hb,he]
  exact (b.record.follows b.chain b.track.toControlled b.track.full b.clear).2

theorem recovered (f : Axes b) (k : ℕ) :
    (2:ℝ)^b.rank k = 1+b.reading k ∧
    (b.above t k ↔ t < (f.signal g (b.beat k)).re) := by
  rw [Logbook.beat,Function.comp_apply,(p.real_axis f (b.bit_pos k).le).1]
  exact ⟨sub_eq_iff_eq_add'.mp (estimate_rank b.record k),Iff.rfl⟩

end Actual

/-- The boost-corrected estimate uses one measured matrix. Both
targets are read on the same observer's proper-time clock. -/
structure Prediction (g : Weaver.Metric) (f : Axes b) : Prop where
  remaining : Tendsto (fun i => Instant.prediction (f.weyl g (b.beat i))/
    (b.endTime-b.beat i)) atTop (𝓝 1)
  next : Tendsto (fun i => Instant.prediction (f.weyl g (b.beat i))/
    (b.beat (i+1)-b.beat i)) atTop (𝓝 1)
  bits : Tendsto (fun i => Optics.balance (f.weyl g (b.beat i))) atTop (𝓝 1)
  hits : Tendsto (fun i => Optics.balance (f.weyl g (b.pulse i))) atTop (𝓝 1)

theorem Actual.forecast (p : Actual g b) (f : Axes b) {c : ℝ}
    (hm : Instant.moving b.a.o c (b.θ 0) b.start) : Prediction g f := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      Optics.balance (f.weyl g (b.age t)) = Optics.balance (b.tide t) ∧
      Instant.prediction (f.weyl g (b.age t)) = Instant.prediction (b.tide t) := by
    rw [f.at_age g ht]
    exact (p.axes f ht).2.2.2
  have hh (k) := he _ (b.bit_pos k).le
  have hp (j) := he _ (b.geodesic.zero.ge.trans (b.w.begin j))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := b.asymptotic hm
  constructor
  · exact h₁.congr fun k => congrArg (· / (b.endTime-b.beat k)) (hh k).2.symm
  · exact h₂.congr fun k => congrArg (· / (b.beat (k+1)-b.beat k)) (hh k).2.symm
  · exact h₃.congr fun k => (hh k).1.symm
  exact h₄.congr fun j => (hp j).1.symm

end
end Tidal.Letter
