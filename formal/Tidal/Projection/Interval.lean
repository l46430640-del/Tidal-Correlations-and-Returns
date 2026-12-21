import Tidal.Projection.Uniform
import Tidal.Plateau.Guard
import Tidal.Window.Duration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant Letter
open Liouville Particle.Sky Tidal.Data
variable {A C x c : ℝ} {b : Logbook A C x} {s : Scale ℕ} {f : ℕ → ℝ}

theorem rest_defect {o : Orbit} {t θ : ℝ} (v : Velocity) (ht : o.a ≤ t) (fast : Prop) :
    defect (Boost.rest (pose o t θ) (lapse o t θ) v) fast =
      defect (Optics.turn v (Tides.A (pose o t θ))) fast := by
  rw [Boost.rest,physical_eq (pose_valid ht θ),Matrix.mul_smul,Matrix.smul_mul]
  exact defect_scale _ _ (Spectral.factor_ne (pose_valid ht θ) (lapse_pos ht θ))

theorem visit (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i) (c : ℝ) :
    Read s (fun i => defect (b.tide (f i)) (moving b.a.o c (b.θ 0) b.start)) 0 := by
  have v := r.visit_at hf
  obtain ⟨X,h,z,n,p,M,l⟩ := v.read b.particle
  obtain ⟨u,y,w,hx,hm⟩ := Tilt.fit r hf p M
  by_cases he : moving b.a.o c (b.θ 0) b.start
  · obtain ⟨σ,hp⟩ := (represent b.track.tail b.geodesic he).boost l l.initial
    simp only [he]
    apply (rapid hp hm hx).congr
    filter_upwards [v.starts] with i hi
    rw [Logbook.tide,← image_eq b.geodesic c (b.dated (hf i))]
    exact (rest_defect _ hi.active _).symm
  have hg : Rest.Depth s b.θ f b.d :=
    ⟨b.clear,.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1⟩
  have hv := (Rest.exceptional b.track.tail b.geodesic he).slow l hg l.initial
  have hh := (hv.matrix.mul hm).mul hv.matrix.transpose
  rw [one_mul,Matrix.transpose_one,mul_one] at hh
  simp only [he]
  apply (quiet hh hx).congr
  filter_upwards [v.starts] with i hi
  exact (rest_defect _ hi.active _).symm

theorem interval (b : Logbook A C x) (c : ℝ) :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ b.band i,
      |defect (b.tide t) (moving b.a.o c (b.θ 0) b.start)| ≤ exp (-(a*Flux.Xi (b.a.T (b.j i)))) := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.last_in i⟩⟩
  obtain ⟨a,ha,he⟩ := uniform (P := fun i => b.band i)
    (f := fun _ t => defect (b.tide t) (moving b.a.o c (b.θ 0) b.start))
    (Instant.xi_top.comp (forward b.era.late))
    (fun _ hu p => visit (b.magnify hu) (f := fun i => (p i).1) (fun i => (p i).2) c)
  exact ⟨a,ha,he.mono fun _ hi _ ht => hi ⟨_,ht⟩⟩

end
end Tidal.Projection
