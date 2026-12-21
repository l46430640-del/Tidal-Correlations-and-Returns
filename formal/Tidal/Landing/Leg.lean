import Tidal.Landing.Work

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {o : Orbit} {a : Train} {i : ℕ} {t u x y C r κ σ : ℝ}

def width (a : Train) (κ : ℝ) (i : ℕ) := exp ((κ - a.T i)/2)
def inward (a : Train) (i : ℕ) (t : ℝ) := -(dir a i * a.o.p t)

structure OnLeg (a : Train) (κ : ℝ) (i : ℕ) (t : ℝ) : Prop where
  after : crest a i ≤ t
  before : t ≤ a.z (i+1)
  small : |a.o.s t| ≤ (a.o.T t+κ)/2

theorem j_small (h : t ∈ leg a i) (hs : |a.o.s t| ≤ (a.o.T t+κ)/2) :
    |a.o.j t| ≤ width a κ i := by
  have ht := (a.starts i).trans h.1
  have he : sinh |a.o.s t| ≤ exp |a.o.s t| := by
    rw [← sinh_add_cosh]
    exact le_add_of_nonneg_right (cosh_pos _).le
  rw [Orbit.j,abs_mul,abs_of_pos (a.o.rpos ht),abs_sinh]
  refine (mul_le_mul_of_nonneg_left he (a.o.rpos ht).le).trans ?_
  rw [← a.o.area_eq ht,← exp_add,width,exp_le_exp]
  have hb : a.T i ≤ a.o.T t := a.o.T_le (a.starts i) h.1
  linarith

theorem remaining (h : t ∈ leg a i) :
    a.v (i+1) ≤ |a.o.p t| + |a.o.j t| := by
  have he := energy_le ((a.starts i).trans h.1) h.2
  rw [energy_zero,Orbit.e] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_abs,sq_abs]
  exact he.trans (by linarith only [show 0 ≤ 2*|a.o.p t| * |a.o.j t| by positivity])

namespace OnLeg
variable (h : OnLeg a κ i t)
include h

theorem mem : t ∈ leg a i := ⟨(top a i).1.1.le.trans h.after,h.before⟩
theorem active : a.o.a ≤ t := (a.starts _).trans h.mem.1

theorem speed : inward a i t = |a.o.p t| := by
  have he := (oriented a i).antitoneOn (Ioo_subset_Icc_self (top a i).1) h.mem h.after
  simp only [(top a i).2,mul_zero] at he
  unfold inward
  rw [← abs_of_nonpos he,abs_mul]
  rcases (orientation a i).1 with hh|hh <;> simp [hh]

theorem speed_bounds :
    a.v (i+1) - width a κ i ≤ inward a i t ∧ inward a i t ≤ a.v (i+1) := by
  refine ⟨?_,?_⟩
  · rw [h.speed]
    linarith only [remaining h.mem,j_small h.mem h.small]
  · have he := (oriented a i).antitoneOn h.mem
      (right_mem_Icc.mpr (a.chain i).ordered.le) h.before
    rw [(orientation a i).2.2] at he
    exact neg_le.mpr he

theorem lower : a.v (i+1)*a.r (i+1) ≤ 2*a.o.n t := by
  linarith only [root a (i+1),a.o.n_le h.active h.before]

theorem upper :
    2*a.o.n t*(a.v i+inward a i t) ≤ a.v i^2 - a.v (i+1)^2 + a.o.R (a.z i)^2/2 := by
  have hw := work (a.starts i) h.mem.1 (orientation a i).1
  have he := energy_le h.active h.before
  rw [energy_zero] at he
  rw [energy_zero,(orientation a i).2.1] at hw
  unfold inward
  linarith only [hw,he,sq_nonneg (a.o.R t)]

end OnLeg

end
end Tidal.Landing
