import Tidal.Conservation.Decay
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

def Conserved (s : Model) (A B : ℝ) : Prop :=
  total s s.energy A = total s s.energy B

theorem interior (h : Conserved s A B) (ht : t ∈ Ioo A B) (x : ℝ) :
    u s.g.v (t,x) = 0 ∧ y s.g.v (t,x) = 0 := by
  have he : total s s.energy =ᶠ[𝓝 t] fun _ => total s s.energy A := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact ((decay s) hr.1.le).antisymm ((le_of_eq h).trans ((decay s) hr.2.le))
  exact equality s (by rw [he.deriv_eq,deriv_const]) x

theorem motionless (h : Conserved s A B) (ht : t ∈ Ioo A B) (x : ℝ) :
    ang (z s.g.v) (t,x) = 0 ∧ ang (w s.g.v) (t,x) = 0 := by
  have hv := s.solution.driven
  have h₁ : (fun r => u s.g.v (r,x)) =ᶠ[𝓝 t] fun _ => 0 :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (interior s h hr x).1
  have h₂ : (fun r => y s.g.v (r,x)) =ᶠ[𝓝 t] fun _ => 0 :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (interior s h hr x).2
  have hu := (at_time (sm_u hv).smooth.contDiffAt (s.Tu (t,x))).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h₁)
  have hy := (at_time (sm_y hv).contDiffAt (s.Ty (t,x))).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h₂)
  obtain ⟨hh,hk⟩ := interior s h ht x
  simp only [hh,hk,mul_zero,zero_mul,add_zero,sub_zero,Model.Xd] at hu hy
  exact ⟨(mul_eq_zero.mp hu).resolve_left (a_pos ..).ne',
    (mul_eq_zero.mp hy).resolve_left (a_pos ..).ne'⟩

theorem spatially_constant (hf : ContDiff ℝ ∞ F) (ht : ∀ x, ang F (t,x) = 0)
    (x y : ℝ) : F (t,x) = F (t,y) := by
  have h := fixed (g := fun r => F (t,r)) (f := fun _ => 0)
    (fun z => ⟨0,(angular (hf.differentiable (by simp) (t,z))).congr_deriv (ht z),
      hasDerivAt_const _ _⟩) y x
  simpa only [sub_zero] using h

theorem no_shear (h : Conserved s A B) (ht : t ∈ Ioo A B) (x : ℝ) : z s.g.v (t,x) = 0 := by
  have hp := s.solution.second
  have hq : s.g.q (t,0) = s.g.q (t,s.P) := by simpa only [cut,zero_add] using (hp.loop t 0).symm
  obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_zero (f := fun y => s.g.q (t,y))
    (f' := fun y => ang s.g.q (t,y)) s.period (cut_cont hp.smooth t).continuousOn hq
    (fun y _ => angular (hp.smooth.differentiable (by simp) (t,y)))
  rw [s.solution.shear,div_eq_zero_iff] at hr
  have ha := (mul_eq_zero.mp (hr.resolve_right (a_pos ..).ne')).resolve_left (exp_ne_zero _)
  exact (spatially_constant (sm_z s.solution.driven)
    (fun y => (motionless s h ht y).1) x r).trans ha

end
end Tidal.Conservation
