import Tidal.Projection.Orient
import Tidal.Projection.Edge
import Tidal.Projection.Center
import Tidal.Dial.Time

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

variable {N : ℕ → Mat}

/-- The original and noisy matrices share the same leading coefficient.
Only the branch comparisons have to use their Frobenius powers. -/
theorem concord (r : b.Zoom s) (c : ℝ) (hf : ∀ i, f i ∈ b.band i)
    (hn : ∀ᶠ i in s.u, sufficient (b.tide (f i)) (N i) (b.area i) (10*s.height i)) :
    ∃ L, Pair s (fun i => b.tide (f i)) L ∧ Pair s N L := by
  have hN := r.calibration (c := c) hf hn
  have v := r.visit_at hf
  obtain ⟨X,h,z,n,p,m,l⟩ := v.read b.particle
  obtain ⟨u,y,w,a,d,hx,hm⟩ := orient r hf p m
  let α i := Dial.unit b.a.o b.θ (f i)
  have ht := v.starts.mono fun _ hi => hi.active
  have hα : ∀ᶠ i in s.u, α i ≠ 0 :=
    ht.mono fun _ hi => factor_ne (pose_valid hi _) (lapse_pos hi _)
  have he (W : ℝ → Velocity) : ∀ᶠ i in s.u, Instant.matrix b.a.o b.θ W (f i) =
      α i • Optics.turn (W (f i)) (Tides.A (Tilt.here b f i)) := by
    filter_upwards [ht] with i hi
    rw [Instant.matrix,Boost.rest,physical_eq (pose_valid hi _),Matrix.mul_smul,Matrix.smul_mul]
    rfl
  by_cases hg : moving b.a.o c (b.θ 0) b.start
  · let q := momentum b.a.o c b.θ b.v
    let V := replica b.a.o c b.θ b.v
    have ha : Read s (fun i => Dial.error b.a q b.particle (f i) (N i)) 0 := by
      refine (r.amount hf (hN.resolve_right fun h => h.1 hg)).congr ?_
      filter_upwards with i
      have hh : imageAt b.a q b.particle (f i) = b.tide (f i) :=
        image_eq b.geodesic c (b.dated (hf i))
      rw [Dial.error,hh]
      rfl
    have hw := represent b.track.tail b.geodesic hg
    obtain ⟨σ,hb⟩ := hw.boost l l.initial
    obtain ⟨_,_,hp⟩ := hw.energy l l.initial
    have hh := ((Read.four s).mul (hp.pow 2)).mul ha
    rw [mul_zero] at hh
    have h₀ := Dial.pull hb hα (N := N) (hh.congr (ht.mono fun i hi =>
      (Dial.cost (a := q) (b := b.a) (p := b.particle) hi (N i)).symm)) hm
    refine ⟨_,((edge hb hm hx).scale hα).congr ?_,((edge hb h₀ hx).scale hα).congr ?_⟩
    · filter_upwards [he V] with i hi
      exact hi.symm.trans (image_eq b.geodesic c (b.dated (hf i)))
    exact (hb.timelike.and hα).mono fun _ hi => Dial.unboost hi.1 hi.2 _
  have hd : Rest.Depth s b.θ f b.d :=
    ⟨b.clear,.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1⟩
  have hv := (Rest.exceptional b.track.tail b.geodesic hg).slow l hd l.initial
  have h₀ := Dial.quiet_bare b.track.tail ht hv m.rn (hN.imp (r.amount hf) And.right) hm
  have hu := (hv.matrix.mul hm).mul hv.matrix.transpose
  rw [one_mul,Matrix.transpose_one,mul_one] at hu
  obtain ⟨d,_,hd,hd',hd₂⟩ := hx.slack hm
  refine ⟨_,((centered hu hx hd hd' hd₂).scale hα).congr ?_,
    ((centered h₀ hx hd hd' hd₂).scale hα).congr ?_⟩
  · exact (he b.v).mono fun _ hi => hi.symm
  exact hα.mono fun _ hi => smul_inv_smul₀ hi _

end
end Tidal.Projection
