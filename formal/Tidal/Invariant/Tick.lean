import Tidal.Invariant.Clock
import Tidal.Invariant.Rate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

/-- The lower proper time bound is simultaneous over the spatial
circle and holds pointwise on a protected radial arc. -/
def Along (s : Model) (r : Reference) (t x : ℝ) :=
  ∀ u ≥ t, Copy s r u x

theorem remaining (h : Along s r t x) :
    2/3*Surge.reserve r.o (r.angle x) t ≤ r.units s*Replica.left s x (r.clock t) := by
  obtain ⟨L,hL,hf⟩ := Surge.lifetime (h t le_rfl).1 (fun u hu => (h u hu).elapsed)
  have he : Tendsto (Replica.elapsed s x) atTop (𝓝 (L/r.units s)) := by
    refine Reference.transfer (r := r) ((hL.div_const (r.units s)).congr ?_)
    intro u
    rw [elapsedAt,mul_div_cancel_left₀ _ (r.positive s).ne']
  rw [Replica.left,Replica.stop,he.limUnder_eq,mul_sub,mul_div_cancel₀ _ (r.positive s).ne']
  exact (hf t le_rfl).1

def reading (s : Model) (T x : ℝ) :=
  Replica.left s x T^8 * ‖s.scalar (T,x)‖^3

theorem rescale {u v l q d : ℝ} (hu : 0 < u) (hl : 0 < l) (hq : 0 ≤ q)
    (hc : 3*d ≤ 2^10*H^8*l^8*q^3) (hp : 2/3*l ≤ u*v) :
    u^4*d ≤ 4*3^7*H^8*(v^8*(u^4*q)^3) := by
  have hr := pow_le_pow_left₀ hl.le (by linarith only [hp] : l ≤ 3/2*(u*v)) 8
  linarith only [mul_le_mul_of_nonneg_left hc (pow_pos hu 4).le,mul_le_mul_of_nonneg_right hr
    (show 0 ≤ u^4*H^8*q^3 by positivity)]

theorem proper (h : Along s r t x) :
    r.units s^4 * gain (r.o.amp t) ≤ (4*3^7)*r.o.h t^8*reading s (r.clock t) x := by
  have hc := h t le_rfl
  have hh := clock hc.1 (r.angle x)
  have hu := r.positive s
  have hr := Surge.reserve_pos hc.1 (r.angle x)
  have hw : ‖s.scalar (r.clock t,x)‖ =
      r.units s^4*‖scalar r.o (t,r.angle x)‖ := by
    change ‖s.scalar (r.site t x)‖ = _
    rw [hc.scalar,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.le]
  rw [reading,hw]
  exact rescale hu hr (norm_nonneg _) hh (remaining h)

end
end Tidal.Invariant
