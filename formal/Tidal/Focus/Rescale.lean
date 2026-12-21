import Tidal.Focus.TimeLimit
import Tidal.FreeFall.Chain
import Tidal.Geometry.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

def point (A d : ℝ) (z : Point) : Point := (A+d*z.1,z.2)

def field (A d b : ℝ) (F : Field) : Field :=
  ⟨fun z => b*F (point A d z),contDiff_const.mul (F.smooth.comp (by unfold point; fun_prop))⟩

theorem partial_t (A d b : ℝ) (F : Field) (z : Point) :
    (field A d b F).dt z = b*(d*rad F (point A d z)) := by
  have ht : HasDerivAt (fun x => A+d*x) d z.1 := by simpa using (hasDerivAt_id' z.1).const_mul d
  apply (radial ((field A d b F).smooth.differentiable (by simp) z)).unique
  have hx := motion (F.smooth.differentiable (by simp) (point A d z))
    ht (hasDerivAt_const z.1 z.2) rfl
  rw [zero_mul,add_zero] at hx
  exact hx.const_mul b

theorem partial_x (A d b : ℝ) (F : Field) (z : Point) :
    (field A d b F).dx z = b*ang F (point A d z) := by
  apply (angular ((field A d b F).smooth.differentiable (by simp) z)).unique
  exact (angular (F.smooth.differentiable (by simp) (point A d z))).const_mul b

def lapse (s : Model) : Field := ⟨s.N,s.smooth_N⟩
def speed (s : Model) : Field := ⟨a s.g.v,sm_a s.solution.driven⟩
def width (s : Model) : Field :=
  ⟨s.Bx,s.smooth_N.div (sm_a s.solution.driven) (fun p => (a_pos _ p).ne')⟩

def normal (s : Model) : Field :=
  ⟨fun p => 1-tr (s.rates p),by
    have h₁ := s.solution.driven
    have hw := (sm_w h₁).smooth
    have hu := (sm_u h₁).smooth
    have hy := sm_y h₁
    have hz := sm_z h₁
    have hd : ContDiff ℝ ∞ s.D := s.solution.sm_d.exp
    simp only [tr,Model.rates,Vacuum.form]
    fun_prop⟩

def side (s : Model) : Field :=
  ⟨fun p => (s.rates p).a,by
    have h₁ := s.solution.driven
    have hw := (sm_w h₁).smooth
    have hu := (sm_u h₁).smooth
    have hy := sm_y h₁
    have hz := sm_z h₁
    simp only [Model.rates,Vacuum.form]
    fun_prop⟩

def logRate (s : Model) : Field :=
  ⟨fun p => s.D p^2/2-tr (s.rates p),by
    have hd : ContDiff ℝ ∞ s.D := s.solution.sm_d.exp
    have hn : ContDiff ℝ ∞ (fun p => 1-tr (s.rates p)) := (normal s).smooth
    convert! ((hd.pow 2).div_const 2).sub (contDiff_const (c := (1:ℝ)) |>.sub hn) using 1
    ext; ring⟩

end
end Tidal.Focus
