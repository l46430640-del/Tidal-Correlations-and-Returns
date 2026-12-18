import Tidal.Rotate.Model

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! Keep the entire symmetric transverse block, including its
off-diagonal entry. Fold the small spatial momentum into the axial
speed. This gives an exact homogeneous solution without a spectral gap
in the estimate. -/

def axial (p j : ℝ) := if p < 0 then -√(p^2+j^2) else √(p^2+j^2)

theorem fold (p j : ℝ) :
    axial p j ^ 2 = p^2+j^2 ∧ |p-axial p j| ≤ |j| := by
  have ha : |p| ≤ √(p^2+j^2) := by
    simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg j) :
      p^2 ≤ p^2+j^2)
  have hb : √(p^2+j^2) ≤ |p|+|j| := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_abs p,sq_abs j,mul_nonneg (abs_nonneg p) (abs_nonneg j)]⟩
  unfold axial
  split
  next h =>
    rw [abs_of_neg h] at ha hb
    rw [neg_sq,sq_sqrt (by positivity),abs_le]
    exact ⟨rfl,by linarith only [ha,abs_nonneg j],by linarith only [hb]⟩
  next h =>
    rw [abs_of_nonneg (not_lt.mp h)] at ha hb
    rw [sq_sqrt (by positivity),abs_le]
    exact ⟨rfl,by linarith only [hb],by linarith only [ha,abs_nonneg j]⟩

theorem diagonal {x d : ℝ} (hd : 0 < d) :
    ∃ a c s : ℝ, 1/2 < a ∧ c^2+s^2 = 1 ∧ a*c^2+(1-a)*s^2 = x ∧
      2*(2*a-1)*c*s = d ∧ 4*a*(1-a) = 4*x*(1-x)-d^2 := by
  let z := √((2*x-1)^2+d^2)
  have hz : 0 < z := by unfold z; positivity
  have hs : z^2 = (2*x-1)^2+d^2 := sq_sqrt (by positivity)
  have hu : |2*x-1| < z := by
    apply lt_of_pow_lt_pow_left₀ 2 hz.le
    rw [sq_abs,hs]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hd)
  let c := √((z+(2*x-1))/(2*z))
  let s := √((z-(2*x-1))/(2*z))
  have hc : c^2 = (z+(2*x-1))/(2*z) :=
    sq_sqrt (div_pos (by linarith only [(abs_lt.mp hu).1]) (by positivity)).le
  have ht : s^2 = (z-(2*x-1))/(2*z) :=
    sq_sqrt (div_pos (by linarith only [(abs_lt.mp hu).2]) (by positivity)).le
  refine ⟨(1+z)/2,c,s,by linarith only [hz],?_,?_,?_,by linarith only [hs]⟩
  · rw [hc,ht]
    field_simp
    ring
  · rw [hc,ht]
    field_simp
    ring
  rw [show 2*((1+z)/2)-1 = z by ring]
  apply (sq_eq_sq₀ (by unfold c s; positivity) hd.le).mp
  rw [mul_pow,mul_pow,hc,ht]
  field_simp
  linarith only [hs]

theorem fit {p : Polar} {h z : ℝ} (hu : p.valid) (hh : p.H = 1) (hd : 0 < p.D)
    (hz : h^2+z^2 = 1) :
    ∃ g : Rotation, 1/2 < g.m.N ∧ (g.state 0).n = p.n ∧ (g.state 0).D = p.D ∧
      g.m.P = axial p.P p.J ∧ g.m.h = h ∧ g.m.z = z := by
  obtain ⟨a,c,s,ha,he,hx,hs,hf⟩ := diagonal (x := p.n) hd
  have hm := hu.2.1
  rw [hh] at hm
  have hv : 4*a*(1-a) = axial p.P p.J ^ 2 := by
    rw [hf,(fold ..).1,hm,add_sub_cancel_right]
  let g : Rotation := ⟨⟨a,axial p.P p.J,h,z,by linarith only [ha],hv,hz⟩,c,s,he⟩
  refine ⟨g,ha,?_,?_,rfl,rfl,rfl⟩
  · rw [Rotation.state,show g.n 0 = p.n by
      rw [Rotation.n,g.start.2.1,g.start.2.2]; exact hx]
  rw [Rotation.state,show g.D 0 = p.D by
    rw [Rotation.D,g.start.2.1,g.start.2.2]; exact hs]

end
end Tidal.Zoom
