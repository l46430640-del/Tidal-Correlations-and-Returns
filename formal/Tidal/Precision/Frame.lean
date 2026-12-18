import Tidal.Precision.Cost
import Tidal.Rest.Covariance

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Axis

structure Same (M N : Mat) : Prop where
  exactRadius : radius M = radius N
  gain : Gstar M = Gstar N
  prediction : tolerance M = tolerance N

theorem triad {e : Axis → Boost.Four} (g : Weaver.Metric) (p : Weaver.Point) (h : Gauge.Ortho e)
    {v : Velocity} (hv : v.unit) (ht : e O = v.atAxis) :
    Same (Gauge.measured g p e) (Vacuum.reading g p v) := by
  have hl : early (Gauge.measured g p e) = early (Vacuum.reading g p v) := by
    rw [early,early,(Gauge.observer g p h hv).1,(Gauge.coordinates h _).1]
  constructor
  · rw [Gauge.rest_change g p h hv]
    have hu := Gauge.rotation h hv ht
    simp only [radius,slack,invariant,Gauge.unmapped,Gauge.power_eq hu,
      ← map_pow,Gauge.trace,Gauge.norm,Gauge.rotate hu.ortho,Matrix.trace_mul_cycle,
      hu.ortho,one_mul]
  all_goals simp only [tolerance,Gstar,coefficient,hl,Gauge.projections g p h hv ht,Gauge.shapes g p h hv]

theorem scale {c : ℂ} (hc : c ≠ 0) (M : Mat) : Same (c • M) M := by
  have he : early (c • M) = early M := by rw [early,early,Tides.units hc]
  constructor
  · rcases (pos M).eq_or_lt with h|h
    · rw [vanishes h.symm,smul_zero]
    rw [formula (M := c • M) (by rw [power_smul]; positivity),formula h,scale_contrast hc]
  all_goals simp only [Gstar,he,Symmetry.spectrum hc,tolerance,coefficient,Instant.shape,Instant.U,
    difference,dark,Tides.units hc]
  rfl

variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}

theorem Cost.congr {V : ι → Mat} (h : Cost l T W) (he : ∀ᶠ i in l, Same (V i) (W i)) :
    Cost l T V := by
  refine ⟨h.small.congr ?_,h.gain.congr ?_,h.law.congr ?_,fun ε hε => ?_⟩
  · exact he.mono fun _ hh => by simp only [hh.exactRadius]
  · exact he.mono fun _ hh => by simp only [hh.gain]
  · exact he.mono fun _ hh => by simp only [hh.prediction,hh.exactRadius]
  filter_upwards [he,h.budget _ hε] with i hi hp
  rwa [hi.gain,hi.exactRadius]

theorem geodesic {θ : ℝ → ℝ} {v : ℝ → Velocity} {c : ℝ} (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hm : moving b.o c (θ 0) (v 0)) :
    Cost l (fun i => b.o.T (t i)) (fun i => matrix b.o θ v (t i)) := by
  refine (cost r (represent r.controlled.tail hv hm)).congr ?_
  filter_upwards [r.arc] with i hi
  change Same (matrix b.o θ v (t i)) (matrix b.o θ (replica b.o c θ v) (t i))
  rw [image_eq hv c (hv.zero.ge.trans (active hi))]
  exact ⟨rfl,rfl,rfl⟩

end
end Tidal.Precision
