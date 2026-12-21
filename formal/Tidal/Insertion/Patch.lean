import Tidal.Insertion.Vary

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}

def delta (g : World) (E : ℝ) (w : Turn.State) :=
  w 4/2 - w 3 - Homogeneous.twist g E

def scale (g : World) (E : ℝ) (w : Turn.State) :=
  g.f (E,0) - 2 * delta g E w / velocity g E

def shear (g : World) (E P d : ℝ) (w : Turn.State) (x : ℝ) :=
  g.q (0,0) + exp (-scale g E w)*w 2*mask P d x*primitive (w 1) (w 0) x

/-- Interpolate the log density, keeping the two masks independent of the
frequency. The coordinates w contain the frequency, the phase, the
momentum and the logarithms of the density and twist energy. -/
def patch (g : World) (E P d : ℝ) (w : Turn.State) : Collar.Piece where
  p
    | .f => fun x => g.f (E,0) - 2*delta g E w*mask P (d/2) x / velocity g E
    | .n => fun x => exp (log (density g E) + mask P d x * (w 3-log (density g E)))
    | .w => fun x => velocity g E + mask P d x *
        (w 2*cos (w 1+w 0*x)/exp (w 3)-velocity g E)
    | .M => fun _ => 0
    | .F => deriv (shear g E P d w)
  d := fun x => Homogeneous.twist g E + delta g E w * mask P (d/2) x
  q := shear g E P d w

theorem shear_smooth (g : World) (E P d : ℝ) :
    ContDiff ℝ ∞ (fun z : Param => shear g E P d z.1 z.2) := by
  have hm := mask_smooth P d
  have hi := sm_integral
  unfold shear scale delta primitive
  fun_prop

theorem vary (g : World) (E P d : ℝ) : Varies (patch g E P d) := by
  have h₁ := mask_smooth P d
  have h₂ := mask_smooth P (d/2)
  refine ⟨fun j => ?_,?_,shear_smooth ..,fun _ _ => exp_pos _⟩
  · cases j
    · simp only [patch,delta]; fun_prop
    · simp only [patch]; fun_prop (disch := intros; positivity)
    · simp only [patch]; fun_prop
    · exact contDiff_const
    exact differentiating (shear_smooth ..)
  simp only [patch,delta]
  fun_prop

theorem Varies.local_field {D : Turn.State → Collar.Piece} (h : Varies D) (w : Turn.State)
    (x : ℝ) (j : Realize.Field) : ContDiffAt ℝ ∞ ((D w).p j) x :=
  ((h.field j).comp (contDiff_const.prodMk contDiff_id)).contDiffAt

theorem valid (h : Branch P g) (hd : 0 < d) (w : Turn.State) (E x : ℝ) :
    (patch g E P d w).Valid x := by
  have hv := vary g E P d
  refine ⟨hv.local_field w x,(hv.twist.comp (contDiff_const.prodMk contDiff_id)).contDiffAt,
    (hv.shear.comp (contDiff_const.prodMk contDiff_id)).contDiffAt,exp_pos _,rfl,?_⟩
  have hu := ((mask_smooth P (d/2)).differentiable (by simp) x).hasDerivAt
  have h₁ := (hu.const_mul (delta g E w)).const_add (Homogeneous.twist g E)
  have h₂ := ((hu.const_mul (2*delta g E w)).div_const (velocity g E)).const_sub (g.f (E,0))
  have hw := h.forward E
  simp only [Collar.Piece.constraint,patch,h₁.deriv,h₂.deriv,mul_zero,add_zero]
  by_cases hh : mask P d x = 0
  · rw [hh]; field_simp; ring
  rw [(nested hd hh).deriv_eq,deriv_const]
  ring

end
end Tidal.Insertion
