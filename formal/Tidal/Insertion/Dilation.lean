import Tidal.Mosaic.Batch
import Tidal.Homogeneous.Labels

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Weaver

def act (F : ℝ) (g : World) : World :=
  ⟨g.v,fun p => g.f p+F,fun p => exp (-F)*g.q p⟩

@[simp] theorem revert_act (g : World) (F : ℝ) : act (-F) (act F g) = g := by
  simp [act,← mul_assoc,← exp_add]

theorem factor (F : ℝ) (g : World) (p : Point) :
    Quadrature.factor (act F g).f p = exp (-F)*Quadrature.factor g.f p := by
  rw [Quadrature.factor,Quadrature.factor,← exp_add]
  simp only [act]; congr 1; ring

theorem law (h : Solution P g) (F : ℝ) : Solution P (act F g) := by
  have hf : Smooth P (act F g).f :=
    ⟨h.first.smooth.add contDiff_const,fun t x => congrArg (· + F) (h.first.loop t x)⟩
  have hq : Smooth P (act F g).q :=
    ⟨contDiff_const.mul h.second.smooth,fun t x => congrArg (exp (-F)*·) (h.second.loop t x)⟩
  refine ⟨h.driven,h.balanced,hf,hq,fun p =>
    ((h.height p).add (Along.const _ _ F)).eq (add_zero _),fun p => ?_,fun p => ?_,fun p => ?_⟩
  · exact (AreaWave.value hf.smooth.contDiffAt).unique
      (((AreaWave.value h.first.smooth.contDiffAt).add (Along.const _ _ F)).eq
        ((add_zero _).trans (h.tilt p)))
  · apply ((h.potential p).scale (exp (-F))).eq
    rw [Quadrature.flux,Quadrature.flux,factor,mul_assoc]
    rfl
  apply (AreaWave.value hq.smooth.contDiffAt).unique
  apply ((AreaWave.value h.second.smooth.contDiffAt).scale (exp (-F))).eq
  rw [factor,mul_assoc,mul_div_assoc]
  exact congrArg (exp (-F)*·) (h.shear p)

theorem match_at (he : full g p = full G p) (F : ℝ) :
    full (act F g) p = full (act F G) p := by
  obtain ⟨h₁,h₂,h₃⟩ := (join_eq ..).mp he
  exact (join_eq ..).mpr ⟨h₁,congrArg (·+F) h₂,congrArg (exp (-F)*·) h₃⟩

theorem unscale (he : full (act F g) p = full G p) :
    full g p = full (act (-F) G) p := by simpa using match_at he (-F)

def restore (F : ℝ) (m : Pilot.Charge) : Pilot.Charge :=
  ⟨m.twist*exp (F/2),m.first*exp (-F/2),m.second*exp (F/2)⟩

theorem pos (hm : 0 < m.twist) (F : ℝ) : 0 < (restore F m).twist :=
  mul_pos hm (exp_pos _)

end
end Tidal.Insertion
