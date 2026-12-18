import Tidal.Instant.Launch
import Tidal.Science.Logbook

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse MeasureTheory Instant Particle Tides
open scoped Classical

/-! Equation (15), evaluated at the actual bit times of a
physical record, and the equality of tidal powers at both cuts. -/

variable {A C x c : ℝ} {a : Train}

namespace Logbook
variable (b : Logbook A C x)

def tide := matrix b.a.o b.θ b.v
def next (k : ℕ) := b.w.bit (k+1)

def power (t : ℕ → ℝ) :=
  Accurate atTop (fun i => b.a.o.T (t i)) (fun i => Optics.balance (b.tide (t i)))

def clocks :=
  Predicts atTop b.a.o b.θ b.v b.w.bit b.next

def particle := Particle.reduce b.a.o b.θ b.v

theorem era : Series b.a b.particle C b.d atTop b.j b.w.bit := by
  have hh (k) := b.record.bit k
  exact ⟨b.track.toControlled,tape_top b.chain,.of_forall fun k => (hh k).1,b.clear,
    .of_forall fun k => ((b.track.full _).speed _ (hh k).1).1,
    .of_forall fun k => .inr (hh k).2⟩

theorem passages : Series b.a b.particle C b.d atTop id b.w.hit := by
  refine ⟨b.track.toControlled,b.a.diverges.comp (tendsto_sub_atTop_nat 1),
    .of_forall b.record.hitArc,b.clear,
    .of_forall fun k => ((b.track.full _).speed _ (b.record.hitArc k)).1,?_⟩
  exact (eventually_ge_atTop b.w.initial).mono fun i hi => .inl (b.record.hit i hi).2

theorem equal {j : ℕ → ℕ} {t : ℕ → ℝ} (r : Series b.a b.particle C b.d atTop j t)
    (hm : moving b.a.o c (b.θ 0) b.start) : b.power t := by
  refine (r.equal (represent b.track.tail b.geodesic hm)).congr ?_
  filter_upwards [r.arc] with i hi
  exact congrArg Optics.balance (image_eq b.geodesic c (b.geodesic.zero.ge.trans (active hi)))

theorem predict (hm : moving b.a.o c (b.θ 0) b.start) :
    b.clocks ∧ b.power b.w.bit ∧ b.power b.w.hit := by
  refine ⟨Predicts.transmit (c := c) b.geodesic (.of_forall fun k =>
    b.geodesic.zero.ge.trans (b.w.start k)) ?_,
    b.equal b.era hm,b.equal b.passages hm⟩
  exact b.era.estimate (represent b.track.tail b.geodesic hm)
    (.of_forall fun k => (b.record.bit k).2)
    (.of_forall fun k => crest_le (b.chain.increasing (Nat.lt_succ_self k)) (b.record.bit (k+1)).1)

theorem asymptotic (hm : moving b.a.o c (b.θ 0) b.start) :
    Tendsto (fun i => prediction (b.tide (b.w.bit i))/
      Duration.left b.a.o b.θ b.v (b.w.bit i)) atTop (𝓝 1) ∧
    Tendsto (fun i => prediction (b.tide (b.w.bit i))/
      (Particle.proper b.a.o b.θ b.v (b.next i)-Particle.proper b.a.o b.θ b.v (b.w.bit i)))
      atTop (𝓝 1) ∧
    Tendsto (fun i => Optics.balance (b.tide (b.w.bit i))) atTop (𝓝 1) ∧
    Tendsto (fun i => Optics.balance (b.tide (b.w.hit i))) atTop (𝓝 1) := by
  obtain ⟨ht,he,hp⟩ := b.predict hm
  obtain ⟨hr,hu⟩ := Predicts.tends ht b.era.late_time
  exact ⟨hr,hu,Accurate.tends he b.era.late_time,Accurate.tends hp b.passages.late_time⟩

end Logbook

theorem predicts_ae (ha : Controlled a C) (h0 : a.o.a = 0) (c m k : ℝ) :
    ∀ᵐ y : Particle.Sky.Plane ∂volume, ∀ b : Logbook A C x, b.a = a → b.θ 0 = y 0 →
      b.start = frameAt a.o (Particle.mark a.o c m k) 0 (y 0) (y 1) →
      b.clocks ∧ b.power b.w.bit ∧ b.power b.w.hit := by
  filter_upwards [moving_ae ha.tail h0 c m k] with y hy b hb hx hv
  exact b.predict (c := c) (by rw [hb,hx,hv]; exact hy)

end
end Tidal.Letter
