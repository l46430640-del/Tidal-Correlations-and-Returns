import Tidal.Geometry.Curvature

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Geometry
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Tidal.Frame
open scoped ContDiff ENat
namespace Model
variable (s : Model) (p : Point)

open Axis
open scoped Matrix

def twistForm (a b : ℝ) :=
  let Γ := s.connection p
  R p*(s.U p*(a+s.g.q p*b)*(Γ O Axis.X B+Γ B Axis.X O) +
    s.V p*b*(Γ O Y B+Γ B Y O))/s.N p

theorem twist_eq (a b : ℝ) : s.twistForm p a b = s.K*b := by
  simp only [twistForm,s.connection_eq,rates,Vacuum.form,gamma]
  have hr : 0 < R p := exp_pos _
  have hn := s.Npos p
  rw [← s.twist p]
  field_simp
  linear_combination (2*s.K*b*s.N p)*(s.area p)

def tangent (i : Fin 3) := s.dual p (space i)

theorem tangential (i : Fin 3) : (s.tangent p i).o = 0 := by
  fin_cases i <;> rfl

def shape (i j : Fin 3) := s.N p *
  Marked.expansion s.A s.K s.b s.g (project (s.tangent p i)) (project (s.tangent p j)) p

theorem variation (v w : Frame.Vector) (hv : v.o = 0) (hw : w.o = 0) :
    rad (Marked.spatialMetric s.A s.K s.b s.g (project v) (project w)) p =
      Frame.inner (timeRow (s.rates p) (s.eval p v)) (s.eval p w) +
      Frame.inner (s.eval p v) (timeRow (s.rates p) (s.eval p w)) := by
  have he : Marked.spatialMetric s.A s.K s.b s.g (project v) (project w) =
      fun q => s.metric q v w := by
    funext q
    rw [s.spatial,hv,mul_zero,zero_mul,zero_add]
  rw [he]
  have h (i) := (s.time_row p v hv i).mul (s.time_row p w hw i)
  apply (value (q := T) (s.smooth_metric v w).contDiffAt).unique
  have hd := ((((h O).neg.add (h Axis.X)).add (h Y)).add (h B))
  simp only [metric,Frame.inner,neg_mul]
  apply hd.eq
  ring

theorem shape_eq (i j : Fin 3) :
    s.shape p i j = -s.connection p (space i) O (space j) := by
  have hn := s.Npos p
  rw [shape,Marked.expansion,s.variation p _ _ (s.tangential p i) (s.tangential p j),
    s.connection_eq]
  change s.N p * (-_ / (2*s.N p)) = _
  simp only [tangent,Frame.inner,timeRow,s.coframe]
  fin_cases i <;> fin_cases j <;> simp [space,gamma] <;> field_simp <;> ring

def sum := s.shape p 0 0+s.shape p 1 1+s.shape p 2 2
def theta := s.sum p/s.N p
def pi : Matrix (Fin 3) (Fin 3) ℝ := (s.sum p)⁻¹ • Matrix.of (s.shape p)

theorem sum_eq : s.sum p = tr (s.rates p) := by
  simp [sum,s.shape_eq,s.connection_eq,space,gamma]

theorem sum_reading : s.sum p = Endpoint.L (Island.reading s.g p.1 p.2) := by
  rw [sum_eq,Endpoint.L,← s.reading]
  rfl

theorem sum_pos : 0 < s.sum p :=
  s.sum_reading p ▸ Endpoint.positive _

theorem positive_expansion : 0 < s.theta p := div_pos (s.sum_pos p) (s.Npos p)

theorem pi_eq : s.pi p = Endpoint.expansion (Island.reading s.g p.1 p.2) := by
  rw [pi,Endpoint.expansion,← s.sum_reading]
  have ht : tr (s.rates p) = s.sum p := (s.sum_eq p).symm
  ext i j
  simp only [Matrix.smul_apply,Matrix.of_apply,s.shape_eq,s.connection_eq,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [space,gamma,ht,Island.reading,Island.waves,mul_inv_rev] <;>
    simp only [rates,Vacuum.form,D] <;> ring


end Model

end
end Tidal.Geometry
