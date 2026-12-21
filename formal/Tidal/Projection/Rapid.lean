import Tidal.Projection.Cubic
import Tidal.Projection.Light

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

/-- The small displacement to the cone still contributes a finite
mixed term. It cancels the entire dependence on the transverse pair. -/
theorem axial_cubic (p : Fast s v σ) (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z') :
    CRead s (fun i => third (foot (turn (v i) (m i)))) (3*Z'^3) := by
  obtain ⟨hq,hf⟩ := original_traces p h
  obtain ⟨ha,_,hi,hp⟩ := axial p h hx
  have hu := amplitude hp hi hq hf ha
  rwa [show X^3+Y^3+Z'^3-3*((X^2+Y^2+Z'^2)/2)*(-Z') = 3*Z'^3 from by
    rw [hx.zero];ring] at hu

theorem rapid (p : Fast s v σ) (h : MRead s m (diag X Y Z')) (hx : Guard.Fits X Y Z') :
    Read s (fun i => defect (turn (v i) (m i)) True) 0 := by
  have hn : ns (3:Z s.K) = 9 := by
    rw [show (3:Z s.K) = 1+1+1 by ring,ns_eq]
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
    ring
  have hu := (axial_cubic p h hx).normSq
  simp only [Complex.normSq_eq_norm_sq,map_mul,map_pow,hn] at hu
  obtain ⟨_,hl,_,_,hz,_⟩ := hx.band
  have := hl.trans_le hz
  apply matched (by positivity) hu
  simpa [model] using (Read.ofNat s 9).mul ((axial p h hx).2.1.pow 3)

end
end Tidal.Projection
