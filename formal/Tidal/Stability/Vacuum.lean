import Tidal.Stability.Orders
import Tidal.Vacuum.World

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! The system of ten combinations used for the vacuum
evolution is diagonal on the entire periodic cylinder. -/

def vacuum : System (Fin 10) where
  V u i := exp (-u.1)*speed i*u.2 0
  F u := reaction (exp (-u.1)) u.2
  velocity := by apply contDiff_pi.mpr; intro i; fun_prop
  force := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [reaction,pack] <;> fun_prop

theorem solve {g : Weaver.Metric} (s : Weaver.Cylinder g) :
    Sol vacuum Weaver.L (Weaver.plane g) := by
  refine ⟨s.smooth,fun t => s.periodic (exp_pos (-t)),?_⟩
  rintro ⟨t,x⟩
  funext i
  have hc := (contDiff_pi.mp s.smooth i).differentiable (by simp) (t,x)
  have ht := (Weaver.radial hc).unique (s.flow (hasDerivAt_id' t) (hasDerivAt_const t x) i)
  have hx := (Weaver.angular hc).unique (s.flow (hasDerivAt_const x t) (hasDerivAt_id' x) i)
  change Weaver.rad _ _ = reaction (exp (-t)) _ i -
    exp (-t)*speed i*Weaver.plane g (t,x) 0 * Weaver.ang _ _
  rw [ht,hx]
  simp only [data]
  ring

variable {u : Flux.Base} {l c r ε : ℝ}

theorem start (hr : 0 < r) (u : Flux.Base) (c l : ℝ) :
    ContDiff ℝ ∞ (fun p : Point => initial u c l r p.1 p.2) := by
  have hn := Data.smooth_density l r
  have hv := Data.smooth_cross hr (Data.area u) (u 1) l
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [start_eq,Domain.source,pack,(Data.gradQ ..).deriv,
    Data.P,Data.Q,Data.F] <;> fun_prop (disch := exact fun _ => (Data.density_pos ..).ne')

theorem curve (h : 0 < r) (z : ∀ ε, Vacuum.World u c l r ε) :
    Family vacuum (u 0) Weaver.L (fun ε => Weaver.plane (z ε).g) := by
  refine ⟨Weaver.pos,fun ε => solve (z ε).regular,?_⟩
  have he : slice (fun ε => Weaver.plane (z ε).g) (u 0) =
      fun p => initial u c l r p.1 p.2 := funext fun p => (z p.1).data _
  rw [he]
  exact start h ..

end
end Tidal.Stability
