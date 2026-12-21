import Tidal.Impulse.Legs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing

structure Fixed (m : Charge) (M : ℝ) : Prop where
  twist : 0 < m.twist
  scale : m.twist⁻¹ ≤ M
  first : |m.first| ≤ M
  second : |m.second| ≤ M

def liftK (M : ℝ) := M+2*M*(M+M)
def liftL (M : ℝ) := 2*expBound (M+M)*M
def liftM (M : ℝ) := 2*M*liftL M
def liftN (M : ℝ) := 2*expBound M*liftK M

namespace Slip

variable (h : Slip g o κ c θ t x E) (hl : Limit o κ c M) (hm : Fixed m M)
include h hl

theorem scale : E ≤ M*length o t := h.area.trans (hl.min_wave h.active)

theorem twist : Bound x (length o t) (dd g o κ t) M :=
  weighted h.d h.unit hl.one (h.scale hl)

theorem height : Bound x (length o t) (fd g o κ θ t) M :=
  weighted h.f h.unit hl.one (h.scale hl)

theorem potential : Bound x (length o t) (cut g.q (clock o κ t)) (M+M) := by
  have hd := weighted h.q h.unit hl.one (h.scale hl)
  have he := hd.add (hl.shear_bound h.active θ x)
  simpa only [qd,shear,sub_add_cancel] using! he

include hm

theorem shift : Bound x (length o t) (cut (shifted g m) (clock o κ t)) (liftK M) := by
  have he := (length_pos h.active).le
  exact (Bound.const he hm.second).sub ((Bound.const he hm.first).mul (h.potential hl))

theorem entry (A : ℝ) {f : ℝ → ℝ} (hf : Bound x (length o t) f A) :
    |deriv (fun y => common o κ t m*f y) x| ≤
      2*M*A*(radius o κ t*o.h t) := by
  have hr := radius_pos o κ t
  have hd : 0 < D o t := exp_pos _
  have hk := hm.twist
  have ha := hf.nonneg
  have := hl.one
  rw [(hf.diff.hasDerivAt.const_mul (common o κ t m)).deriv,abs_mul,common,
    abs_of_pos (div_pos (mul_pos hr hd) hk)]
  apply (mul_le_mul_of_nonneg_left hf.slope (by positivity)).trans
  rw [show radius o κ t*D o t/m.twist*(A*length o t) =
    m.twist⁻¹*(radius o κ t*A)*(length o t*D o t) by ring]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hm.scale (mul_nonneg hr.le ha)) (split h.active)
    (mul_nonneg (length_pos h.active).le hd.le) (by positivity)
  exact hh.trans_eq (by ring)

theorem gradients (hg : Quadrature.Solution P g) :
    let p : Weaver.Point := (clock o κ t,x)
    |Weaver.ang (metric g m).l p| ≤ 2*M*liftL M*(radius o κ t*o.h t) ∧
    |Weaver.ang (metric g m).m p| ≤ 2*M*liftM M*(radius o κ t*o.h t) ∧
    |Weaver.ang (metric g m).k p| ≤ 2*M*liftN M*(radius o κ t*o.h t) := by
  have hv := valid hg hm.twist
  have he {F : Weaver.Scalar} (hs : Quadrature.Smooth P F) :
      Weaver.ang F (clock o κ t,x) = deriv (cut F (clock o κ t)) x :=
    (congrFun (slope hs.smooth (clock o κ t)) x).symm
  dsimp only
  rw [he hv.l,he hv.m,he hv.k,l_eq o κ θ t,m_eq o κ θ t,k_eq o κ t]
  have hs := (length_pos h.active).le
  have hf := h.height hl
  have hd := h.twist hl
  have hl' := ((hd.sub hf.half).exponential hs).mul (hl.root_bound h.active θ x)
  have hm' := (Bound.const hs hm.first).mul
    (((hd.sub hf).exponential hs).mul (hl.cone_bound h.active θ x))
  have hk := (hd.exponential hs).mul (h.shift hl hm)
  exact ⟨h.entry hl hm _ hl',h.entry hl hm _ hm',h.entry hl hm _ hk⟩

end Slip

end
end Tidal.Impulse
