import Tidal.Science.Unique
import Tidal.Science.Remaining

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Motion Particle
variable {A C x t r : ℝ}

namespace Logbook
variable (b : Logbook A C x)

def age := Particle.proper b.a.o b.θ b.v
def endTime := Duration.stop b.a.o b.θ b.v
def life := Ico 0 b.endTime
def parameter := atTime b.age

theorem age_zero : b.age 0 = 0 := by simp [age,Particle.proper,Frame.primitive]

theorem ages : Tendsto b.age atTop (𝓝 b.endTime) :=
  (Duration.finishes b.track.tail b.geodesic).1

theorem alive (ht : 0 ≤ t) : b.age t ∈ b.life :=
  ⟨b.age_zero.ge.trans (b.geodesic.strict.monotoneOn (mem_Ici.mpr le_rfl) ht ht),
    sub_pos.mp ((Duration.finishes b.track.tail b.geodesic).2 t ht).1⟩

theorem end_pos : 0 < b.endTime := b.age_zero.ge.trans_lt (b.alive le_rfl).2

theorem time (hr : r ∈ b.life) : 0 ≤ b.parameter r ∧ b.age (b.parameter r) = r := by
  obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop 0).and (b.ages.eventually_const_lt hr.2)).exists
  have hc : ContinuousOn b.age (Ici 0) :=
    fun _ ht => (b.geodesic.dproper ht).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht (hc.mono Icc_subset_Ici_self)
    (show r ∈ Icc (b.age 0) (b.age t) from ⟨b.age_zero.le.trans hr.1,hh.le⟩)
  exact Function.invFunOn_pos (f := b.age) (s := Ici (0:ℝ)) ⟨u,hu.1,he⟩

theorem at_age (ht : 0 ≤ t) : b.parameter (b.age t) = t :=
  b.geodesic.strict.injOn.leftInvOn_invFunOn ht

theorem calendar : BijOn b.age (Ici 0) b.life :=
  ⟨fun _ ht => b.alive ht,b.geodesic.strict.injOn,
    fun _ hr => ⟨_,(b.time hr).1,(b.time hr).2⟩⟩

theorem change (hr : r ∈ b.life) :
    ∃ v > 0, HasDerivWithinAt b.parameter v b.life r := by
  have ht := (b.time hr).1
  have hd := b.geodesic.rate_pos ht
  have hc : Tendsto b.parameter (𝓝[b.life] r) (𝓝[univ] b.parameter r) := by
    rw [nhdsWithin_univ]
    exact Motion.inverse_cont b.geodesic.strict (s := b.life) (fun _ h => b.time h) r hr
  exact ⟨_,inv_pos.mpr hd,
    ((b.geodesic.dproper ht).hasFDerivAt_equiv hd.ne').hasFDerivWithinAt.of_local_left_inverse hc hr
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ h => (b.time h).2)⟩

theorem bit_pos (k : ℕ) : 0 < b.w.bit k :=
  (b.geodesic.zero.ge.trans (b.w.begin _)).trans_lt
    ((b.record.chronology b.chain b.track.full).2.2 k).1

theorem hit_top : Tendsto b.w.hit atTop atTop := (b.record.prefixTimes b.chain).1

theorem bit_top : Tendsto b.w.bit atTop atTop := (b.record.prefixTimes b.chain).2

theorem finite_lifetime :
    StrictMono (b.age ∘ b.w.bit) ∧ Tendsto (b.age ∘ b.w.bit) atTop (𝓝[<] b.endTime) :=
  ⟨fun _ _ h => b.geodesic.strict (b.bit_pos _).le (b.bit_pos _).le
    ((b.record.chronology b.chain b.track.full).2.1 h),
    tendsto_nhdsWithin_iff.mpr ⟨b.ages.comp b.bit_top,
      .of_forall fun k => (b.alive (b.bit_pos k).le).2⟩⟩

end Logbook

end
end Tidal.Letter
