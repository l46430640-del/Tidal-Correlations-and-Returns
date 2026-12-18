import Tidal.Bell.Beam
import Tidal.Bell.Marks

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell.Beam
noncomputable section
open Turn Letter Pulse
open scoped Classical

variable {C p : ℝ} {u : Flux.Base} {v : Particle.Velocity} {S : Set ℝ}
  (b : Beam u C S p v)

def trace (z : S × Ici (0:ℝ)) := Tides.S (body (b.book z.1).a (b.book z.1).θ z.2)

theorem trace_cont : Continuous b.trace := by
  apply continuous_iff_continuousAt.mpr
  intro z E hE
  change ∀ᶠ y in 𝓝 z, b.trace y ∈ E
  apply Residue.ultra
  intro f hf
  have hl : Tendsto Prod.fst f (𝓝 z.1) := continuous_fst.continuousAt.tendsto.mono_left hf
  let t (x : S × Ici (0:ℝ)) := x.2.val
  have ht : Tendsto t f (𝓝 z.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.mono_left hf
  have hh := b.angle_lim hl ht fun i => i.2.property
  have hp := (b.nearby hl).polar ht (.of_forall fun i => i.2.property)
    ((continuous_sin.tendsto _).comp hh) ((continuous_cos.tendsto _).comp hh)
  let a := b.book z.1
  obtain ⟨i,hi⟩ := Pulse.cover ((a.track.launch.trans a.geodesic.zero).le.trans z.2.property)
  obtain ⟨_,_,hc⟩ := (a.track.full i).inspect hi
  exact (hp.invariants (tendsto_const_nhds (x := (0:ℝ))) hc.1).2.1 hE

theorem measurable_bit (i : ℕ) : Measurable (fun l => (b.book l).w.bit i) := by
  apply timings b.trace_cont
  · exact fun l k => (b.launch l).start.ge.trans ((b.book l).w.start k)
  · exact fun l s => (b.book l).record.all_bits ((b.launch l).zero.le.trans s.property)
  exact fun l => ((b.book l).record.chronology (b.book l).chain (b.book l).track.full).2.1

theorem decoder : Continuous fun s : Ioi (1:ℝ) => Ranks.decode s := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨hx,h₁⟩ := Ranks.decoded x.property
  obtain ⟨hy,h₂⟩ := Ranks.decoded y.property
  simpa [Subtype.dist_eq,Real.dist_eq,h₁,h₂] using Ranks.lipschitz hx hy

/-- The value at any fixed positive crossing is a Borel function
of the expansion, for any fixed rider on either arc. -/
theorem measurable_reading (i : ℕ) : Measurable (fun l => (b.book l).reading i) := by
  have ht : Measurable (fun l => (⟨(b.book l).w.bit i,
      (b.launch l).start.ge.trans ((b.book l).w.start i)⟩ : Ici (0:ℝ))) :=
    (b.measurable_bit i).subtype_mk
  have hr := (Complex.continuous_re.comp b.trace_cont).measurable.comp (measurable_id.prodMk ht)
  exact decoder.measurable.comp (hr.subtype_mk (h := fun l => ((b.book l).record.bit i).2.2))

end
end Tidal.Bell.Beam
