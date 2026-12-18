import Tidal.Zoom.Across

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Axis

namespace Chart
variable (d : Chart)

def Ω := d.H/d.L
def k₁ := 1/(d.Ω*U d.o d.t d.θ)
def k₂ := 1/(d.Ω*V d.o d.t d.θ)
def Q := shear d.o d.c d.t d.θ
def move₁ (θ : ℝ) :=
  meanA d.o d.c d.t*(θ-d.θ)+waveA d.o d.t*(sin θ-sin d.θ)
def move₂ (θ : ℝ) := A₂ d.o d.t*(θ-d.θ)

def place (v : Axis → ℝ) : Axis → ℝ
  | O => d.clock (v O)
  | X => d.k₁*v X-d.Q*(d.k₂*v Y)-d.move₁ (d.angle (v B))
  | Y => d.k₂*v Y-d.move₂ (d.angle (v B))
  | B => d.angle (v B)

def reverse (p : Axis → ℝ) : Axis → ℝ
  | O => (p O-d.t)*d.H
  | X => (p X+d.move₁ (p B)+d.Q*(p Y+d.move₂ (p B)))/d.k₁
  | Y => (p Y+d.move₂ (p B))/d.k₂
  | B => (p B-d.θ)*d.H/d.R

theorem smooth :
    ContDiff ℝ ∞ d.place ∧ ContDiff ℝ ∞ d.reverse := by
  constructor <;> apply contDiff_pi.mpr <;> intro i <;> cases i <;>
    simp only [place,reverse,move₁,move₂,angle,clock] <;> fun_prop

variable (ht : d.o.a ≤ d.t)
include ht

theorem positive : 0 < d.H ∧ 0 < d.R ∧ 0 < d.L ∧ 0 < d.Ω ∧ 0 < d.k₁ ∧ 0 < d.k₂ := by
  have hh : 0 < d.H := d.o.hpos ht
  have hl : 0 < d.L := lapse_pos ht _
  have ho : 0 < d.Ω := div_pos hh hl
  exact ⟨hh,d.o.rpos ht,hl,ho,one_div_pos.mpr (mul_pos ho (U_pos ..)),
    one_div_pos.mpr (mul_pos ho (V_pos ht _))⟩

theorem coordinates :
    Function.LeftInverse d.reverse d.place ∧ Function.RightInverse d.reverse d.place := by
  obtain ⟨hh,hr,_,_,h1,h2⟩ := d.positive ht
  constructor
  · intro p
    funext i
    cases i <;> simp only [place,reverse,clock,angle,add_sub_cancel_left] <;>
      field_simp <;> ring
  intro p
  have ha : d.angle ((p B-d.θ)*d.H/d.R) = p B := by
    rw [angle]; field_simp; ring
  funext i
  cases i <;> simp only [place,reverse,clock,ha] <;> field_simp <;> ring

omit ht in
def step (v : Axis → ℝ) (i : Axis) (s : ℝ) (j : Axis) := v j+s*unit i j

omit ht in
def velocity (v : Axis → ℝ) (i : Axis) : Frame.Vector :=
  let θ := d.angle (v B)
  ⟨unit i O/d.H,
   d.k₁*unit i X-d.Q*(d.k₂*unit i Y)-A₁ d.o d.c d.t θ*(d.R/d.H*unit i B),
   d.k₂*unit i Y-A₂ d.o d.t*(d.R/d.H*unit i B),d.R/d.H*unit i B⟩

omit ht in
def unpack (w : Frame.Vector) : Axis → ℝ
  | O => w.o
  | X => w.x
  | Y => w.y
  | B => w.b

omit ht in
theorem jacobian (v : Axis → ℝ) (i j : Axis) :
    HasDerivAt (fun s => d.place (step v i s) j) (unpack (d.velocity v i) j) 0 := by
  have h (j : Axis) : HasDerivAt (fun s => step v i s j) (unit i j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (unit i j)).const_add (v j))
  have ha := ((h B).const_mul (d.R/d.H)).const_add d.θ
  cases j with
  | O => exact ((h O).div_const d.H).const_add d.t
  | B => exact ha
  | Y =>
    exact ((h Y).const_mul d.k₂).sub
      ((ha.sub_const d.θ).const_mul (A₂ d.o d.t))
  | X =>
    have hb := ((ha.sub_const d.θ).const_mul (meanA d.o d.c d.t)).add
      ((ha.sin.sub_const (sin d.θ)).const_mul (waveA d.o d.t))
    convert! (((h X).const_mul d.k₁).sub (((h Y).const_mul d.k₂).const_mul d.Q)).sub hb using 1
    simp [velocity,unpack,step,angle,A₁]
    ring

theorem basis (v : Axis → ℝ) (i j : Axis) :
    unpack (d.profile (d.angle (v B)) i) j = d.Ω*unpack (d.velocity v i) j := by
  obtain ⟨hh,hr,hl,ho,h1,h2⟩ := d.positive ht
  have hu := U_pos d.o d.t d.θ
  have hv := V_pos ht d.θ
  have hb := base_pos ht d.θ
  have he : d.L = d.R*base d.o d.t d.θ := (light ..).symm
  cases i <;> cases j <;>
    simp [profile,dual,velocity,unpack,unit,k₁,k₂,Q] <;>
    try (field_simp; done)
  all_goals simp only [Ω,← show d.L = lapse d.o d.t d.θ from rfl,he]; field_simp

theorem homothety (v : Axis → ℝ) (i j : Axis) :
    d.form (v O) (v B) i j = d.Ω*values d.o d.c (d.clock (v O)) (d.angle (v B))
      (d.velocity v i) j := by
  have ho := d.basis ht v i O
  have hx := d.basis ht v i X
  have hy := d.basis ht v i Y
  have hb := d.basis ht v i B
  simp only [unpack] at ho hx hy hb
  cases j <;> simp only [form,values,ho,hx,hy,hb] <;> ring

omit ht in
def metric (i j : Axis) (u r : ℝ) :=
  Frame.inner (d.form u r i) (d.form u r j)

theorem pullback (v : Axis → ℝ) (i j : Axis) :
    d.metric i j (v O) (v B) = d.Ω^2*metricAt d.o d.c (d.place v O) (d.place v B)
      (d.velocity v i) (d.velocity v j) := by
  simp only [metric,metricAt,Frame.inner,place,d.homothety ht]
  ring

end Chart

end
end Tidal.Zoom
