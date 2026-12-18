import Tidal.Stability.Jet
import Tidal.Stability.Curve

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! All prolonged initial fields come from the original Cauchy
data by spatial differentiation and the equation. -/

variable {ι : Type} [Fintype ι] {A P : ℝ} {E : System ι} {f : ℝ → Point → Vec ι}

theorem slice_space (h : Family E A P f) :
    slice (fun r => X (f r)) A = X (slice f A) := by
  funext q i
  have hd := (contDiff_pi.mp (h.solve q.1).smooth i).differentiable (by simp) (A,q.2)
  have hd' := (contDiff_pi.mp h.start i).differentiable (by simp) q
  exact (Weaver.angular hd).unique (Weaver.angular hd')

theorem Family.slope (h : Family E A P f) (v : Point) :
    ContDiff ℝ ∞ (slice (fun r => D v (f r)) A) := by
  have hx : ContDiff ℝ ∞ (slice (fun r => X (f r)) A) :=
    (slice_space h).symm ▸ smooth_D h.start _
  have hd : ContDiff ℝ ∞ (fun p : Point => (A,slice f A p)) := contDiff_const.prodMk h.start
  have he : slice (fun r => D v (f r)) A = fun p =>
      v.1 • E.F (A,slice f A p) + (v.2 • slice (fun r => X (f r)) A p -
        v.1 • (E.V (A,slice f A p)*slice (fun r => X (f r)) A p)) :=
    funext fun p => direction (h.solve p.1) v (A,p.2)
  rw [he]
  have hf := E.force.comp hd
  have hv := E.velocity.comp hd
  exact (hf.const_smul v.1).add ((hx.const_smul v.2).sub ((hv.mul hx).const_smul v.1))

theorem Family.extend (h : Family E A P f) (v : Point) :
    Family (Stability.extend E v) A P (fun r => jet v (f r)) :=
  ⟨h.pos,fun r => prolong (h.solve r) v,smooth_stack h.start (h.slope (0,1)) (h.slope v)⟩

end
end Tidal.Stability
