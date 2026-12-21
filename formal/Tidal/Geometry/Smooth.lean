import Tidal.Geometry.Gauss

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

theorem smooth_N : ContDiff ℝ ∞ s.N :=
  (Marked.smooth_lapse s.K).comp (show ContDiff ℝ ∞ s.here from contDiff_id.prodMk s.field)

theorem smooth_rates (i : Fin 4) :
    ContDiff ℝ ∞ (fun q : Point => Island.waves s.g q.1 q.2 i) := by
  have h := s.solution.driven
  fin_cases i
  · exact (sm_w h).smooth
  · exact (sm_u h).smooth
  · exact sm_y h
  · exact sm_z h

def probe : Endpoint.Probe := Island.reading s.g p.1 p.2

theorem smooth_probe : ContDiff ℝ ∞ s.probe := by
  refine (contDiff_pi.mpr s.smooth_rates).prodMk
    (s.solution.sm_d.exp.prodMk (contDiff_pi.mpr fun i => ?_))
  have h := s.smooth_rates i
  have he : (fun p : Point => deriv (fun y => Island.waves s.g p.1 y i) p.2) =
      ang (fun q => Island.waves s.g q.1 q.2 i) :=
    funext fun p => (angular (h.differentiable (by simp) p)).deriv
  exact (sm_a s.solution.driven).mul (he.symm ▸ Evolve.diff_smooth h (0,1))

def rawMatrix (z : Endpoint.Probe) : Tides.Mat :=
  Matrix.of (W (Endpoint.frame z).u (Endpoint.frame z).b).entry

theorem raw_eq : s.normalWeyl p = rawMatrix (s.probe p) := by
  apply Matrix.ext
  intro i j
  rw [s.measured,Matrix.of_apply,(s.equations p).weyl,s.reading]
  rfl

theorem smooth_raw (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z => rawMatrix z i j) := by
  simp only [rawMatrix,Matrix.of_apply]
  have h : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  fin_cases i <;> fin_cases j <;>
    simp [W,Frame.E,M,combine,Frame.Sym.entry,Endpoint.frame,Vacuum.full,Vacuum.variation,
      Vacuum.form,Complex.mk_eq_add_mul_I] <;> fun_prop

theorem smooth_entry (i j : Fin 3) :
    ContDiff ℝ ∞ (fun q => s.normalWeyl q i j) := by
  simp_rw [s.raw_eq]
  exact (smooth_raw i j).comp s.smooth_probe

theorem smooth_physical (i j : Fin 3) : ContDiff ℝ ∞ (fun q => s.physical q i j) := by
  have hn : ContDiff ℝ ∞ (fun q => (s.N q:ℂ)) := Complex.ofRealCLM.contDiff.comp s.smooth_N
  exact ((hn.pow 2).inv fun q => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (s.Npos q).ne')).mul
    (s.smooth_entry i j)

theorem smooth_scalar : ContDiff ℝ ∞ s.scalar := by
  unfold scalar
  simp only [sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (s.smooth_physical i j).mul (s.smooth_physical j i)


end Model

end
end Tidal.Geometry
