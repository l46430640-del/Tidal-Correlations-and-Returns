import Tidal.ImpulseLimit.Observer
import Tidal.Radial.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ImpulseLimit
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Scattering
open scoped Classical
variable {o : Orbit} {t u c m k : ℝ} {q : Plane} {z : Joint.Space}

open Geometry Replica
variable {s : Model} {r : Reference} {μ : Plane} {T : ℝ}
/-- Radial parameters on the launch slice, twist, the two conserved
numbers (μ₁,dμ), then the initial angle and mechanical momentum. -/
abbrev Report := Radial.Parameters × ℝ × Plane × Plane

def admissible (y : Report) := Radial.allowed y.1 ∧ 0 < y.2.1

def encode (y : Report) : Joint.Space :=
  (![y.2.2.1 0,y.1.2.1*y.2.2.1 1],(Radial.normalized y.1).2,
    ![y.2.2.2 0,y.2.1*y.1.2.1*y.2.2.2 1])

def endValue (y : Report) := value (encode y)/(y.2.1*y.1.2.1)

variable {y : Report} {D : Set Report} {R ω K θ : ℝ} {v : Flux.Screen} {b : Marked.Base}

theorem allowed (h : admissible y) : active (encode y) :=
  (Radial.active ..).2 h.1.2.2.2

theorem encode_continuous (hd : ∀ y ∈ D, admissible y) : ContinuousOn encode D := by
  have ht := (Radial.continuous (D := {d | Radial.allowed d}) fun _ h => h).comp
    (continuous_fst (X := Radial.Parameters) (Y := ℝ × Plane × Plane)).continuousOn
    (show MapsTo Prod.fst D {d | Radial.allowed d} from fun y hy => (hd y hy).1)
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i => ?_)
    (ht.snd.prodMk (continuousOn_pi.mpr fun i => ?_))
  all_goals fin_cases i <;> fun_prop

/-- Continuity in the radial background and the launch jointly.
The initial connection enters only through the mechanical momentum. -/
theorem stability : ContinuousOn endValue {y | admissible y} := by
  have hd := encode_continuous (D := {y | admissible y}) fun _ h => h
  exact (continuous.comp hd fun _ h => allowed h).div (by fun_prop)
    fun _ h => (mul_pos h.2 h.1.2.1).ne'

theorem physical (hs : Radial.Realizes R ω v c θ K b s) (hR : 0 < R) (hω : 0 < ω)
    (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) (μ q : Plane) :
    let y : Report := ((R,ω,v),K,![μ 0,μ 1-c*μ 0],
      ![θ+ω*q 0,q 1-Transport.shift s μ (q 0)])
    admissible y ∧ Transport.residual s μ q = endValue y := by
  obtain ⟨o,_,he,hh⟩ := hs.history hR hω hn ha
  have hk : 0 < K := hs.twist ▸ s.positive
  refine ⟨⟨⟨hR,hω,hn,ha⟩,hk⟩,?_⟩
  have hv := identifies hh.radial μ q
  simp only [inputs,Returns.base,Transport.inject,Reference.angle,Transport.scale,he,
    hs.twist,exp_log hω] at hv
  dsimp only [endValue,encode,Radial.normalized, Matrix.cons_val]
  exact (eq_div_iff (mul_pos hk hω).ne').mpr ((mul_comm _ _).trans hv.symm)

end
end Tidal.ImpulseLimit
