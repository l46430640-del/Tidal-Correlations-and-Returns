import Tidal.Taub.Profile

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Axis

/-! A normalized orthonormal coframe, acting on an arbitrary
constant coordinate vector. r is the transverse coordinate. -/

namespace Profile
variable (m : Profile) (u r : ℝ)

def a (u : ℝ) := √(m.c u)
def b (d u : ℝ) := exp (-d*u)*m.a u
def vol (u : ℝ) := m.b 1 u
def rho (u : ℝ) := exp (m.N*u)
def twist := m.P*m.z

def form (u r : ℝ) (v : Axis → ℝ) : Axis → ℝ
  | O => m.vol u*v O
  | X => (v X+m.twist*r*v Y)/m.a u
  | Y => m.b m.N u*v Y
  | B => m.b (1-m.N) u*v B

def metric (u r : ℝ) (v w : Axis → ℝ) := Frame.inner (m.form u r v) (m.form u r w)

theorem apos : 0 < m.a u := sqrt_pos.mpr (m.positive u)
theorem asq : m.a u^2 = m.c u := sq_sqrt (m.positive u).le
theorem volpos : 0 < m.vol u := mul_pos (exp_pos _) (m.apos u)
theorem volume : 1/m.a u*m.b m.N u*m.b (1-m.N) u = m.vol u := by
  have := m.apos u
  simp only [vol,b,neg_mul,one_mul,sub_mul]
  field_simp
  rw [← exp_add]
  congr 2
  ring

theorem initial_form (v : Axis → ℝ) : m.form 0 0 v = v := by
  funext i
  cases i <;> simp [form,vol,b,a,m.initial.1]

theorem da : HasDerivAt m.a (m.y u*m.a u) u := by
  convert! (m.dc u).1.sqrt (m.positive u).ne' using 1
  have := m.apos u
  change m.y u*m.a u = _/(2*m.a u)
  rw [y,h₁,← m.asq]
  field_simp

theorem db (d : ℝ) : HasDerivAt (m.b d) ((m.y u-d)*m.b d u) u := by
  convert! (((hasDerivAt_id' u).const_mul (-d)).exp.mul (m.da u)) using 1
  unfold b
  ring

theorem drho : HasDerivAt m.rho (m.N*m.rho u) u := by
  convert! ((hasDerivAt_id' u).const_mul m.N).exp using 1
  unfold rho
  ring

theorem time (v : Axis → ℝ) (i : Axis) :
    HasDerivAt (fun t => m.form t r v i)
      (timeRow (m.state u).rates (m.form u r v) i) u := by
  cases i with
  | O =>
    convert! (m.db u 1).mul_const (v O) using 1
    simp only [form,timeRow,state,vol,tr,Polar.rates,y]
    ring
  | X =>
    convert! ((hasDerivAt_const u (v X+m.twist*r*v Y)).div (m.da u) (m.apos u).ne') using 1
    simp only [form,timeRow,state,Polar.rates,y]
    have := m.apos u
    field_simp
    ring
  | Y =>
    convert! (m.db u m.N).mul_const (v Y) using 1
    simp only [form,timeRow,state,Polar.rates,y]
    ring
  | B =>
    convert! (m.db u (1-m.N)).mul_const (v B) using 1
    simp only [form,timeRow,state,tr,Polar.rates,y]
    ring

theorem space (v : Axis → ℝ) (i : Axis) :
    HasDerivAt (fun x => m.form u x v i)
      (m.rho u*spaceRow (m.state u).rates 0 (m.form u r v) i) r := by
  cases i
  all_goals simp [spaceRow,form,state,Polar.rates]
  all_goals first | exact hasDerivAt_const .. | skip
  convert! (((((hasDerivAt_id' r).const_mul m.twist).mul_const (v Y)).const_add
    (v X)).div_const (m.a u)) using 1
  rw [rho,b,z₁,twist,← m.asq,neg_mul,exp_neg]
  have := m.apos u
  field_simp

def dual (u r : ℝ) : Axis → Axis → ℝ
  | O => fun i => if i = O then 1/m.vol u else 0
  | X => fun i => if i = X then m.a u else 0
  | Y => fun i => if i = Y then 1/m.b m.N u else if i = X then -m.twist*r/m.b m.N u else 0
  | B => fun i => if i = B then 1/m.b (1-m.N) u else 0

theorem frame (i j : Axis) : m.form u r (m.dual u r i) j = if i = j then 1 else 0 := by
  have := m.apos u
  have hb (d) : 0 < m.b d u := mul_pos (exp_pos _) this
  have hl := m.volpos u
  cases i <;> cases j <;> simp [dual,form,(hb _).ne',hl.ne',this.ne']
  ring

theorem speed : m.vol u/m.b (1-m.N) u*m.rho u = 1 := by
  have := m.apos u
  simp only [vol,b,rho]
  field_simp
  rw [← exp_add]
  congr 1
  ring

def row (u r : ℝ) (i : Axis) (v : Axis → ℝ) (k : Axis) : ℝ := match i with
  | O => deriv (fun t => m.form t r v k) u
  | B => m.vol u/m.b (1-m.N) u*deriv (fun x => m.form u x v k) r
  | _ => 0

theorem change_eq (i j k : Axis) :
    m.row u r i (m.dual u r j) k =
      change (m.state u).rates 0 i (fun a => if j = a then 1 else 0) k := by
  rw [← funext (m.frame u r j)]
  cases i with
  | O => exact (m.time u r _ _).deriv
  | B => rw [row,(m.space u r _ k).deriv,← mul_assoc,m.speed,one_mul]; rfl
  | _ => rfl

theorem bracket_eq (i j k : Axis) :
    m.row u r j (m.dual u r i) k - m.row u r i (m.dual u r j) k =
      bracket (m.state u).rates i j k := by
  rw [m.change_eq,m.change_eq]
  cases i <;> cases j <;> cases k <;> simp [change,timeRow,spaceRow,bracket]

theorem connection (i j k : Axis) :
    m.vol u*deriv (fun t => gamma (m.state t).rates i j k / m.vol t) u =
      gamma (m.state u).jet.t i j k ∧ gamma (m.state u).jet.b i j k = 0 := by
  have hl : HasDerivAt m.vol (-tr (m.state u).rates*m.vol u) u := by
    convert! m.db u 1 using 1
    rw [vol,tr,state,Polar.rates,y]
    ring
  rw [((m.flow u).connection hl (m.volpos u) i j k).deriv,
    mul_div_cancel₀ _ (m.volpos u).ne']
  refine ⟨rfl,?_⟩
  cases i <;> cases j <;> cases k <;>
    simp [gamma,tr,Polar.jet,Polar.diff,Polar.rates,Polar.turn,state,Polar.bend]

end Profile

end
end Tidal.Taub
