import Tidal.Vacuum.Transfer
import Tidal.Boost.Orthogonal
import Tidal.Particle.Lift

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Both free fall and the measured complex tidal tensor refer to
the common global metric. The parameter may be any increasing time;
the two Killing coordinates are included, on their universal cover. -/

open Turn Particle

def reading (g : Weaver.Metric) (p : Point) (v : Velocity) : Tides.Mat :=
  ((N g p : ℂ)^2)⁻¹ • Boost.observed (jet g p) (Boost.boost v)

def FallAt (g : Weaver.Metric) (T ξ η θ τ : ℝ → ℝ) (v : ℝ → Velocity) (t : ℝ) :=
  (v t).unit ∧ ∃ (d : Frame.Vector) (r : ℝ),
    let p := radius (T t,θ t)
    0 < r ∧ 0 < d.o ∧
    HasDerivAt T d.o t ∧ HasDerivAt ξ d.x t ∧ HasDerivAt η d.y t ∧ HasDerivAt θ d.b t ∧
    HasDerivAt τ r t ∧
    (∀ i, eval g p d i = r*(v t).atAxis i) ∧
    (∀ i, HasDerivAt (fun s => (v s).atAxis i)
      (r*acceleration (rates g p) (v t) i/N g p) t)

def Fall (g : Weaver.Metric) (T ξ η θ τ : ℝ → ℝ) (v : ℝ → Velocity) :=
  ∀ t ≥ 0, FallAt g T ξ η θ τ v t

variable {g : Weaver.Metric} {o : Orbit} {c t x A : ℝ} {θ : ℝ → ℝ} {u : ℝ → Velocity}

theorem Local.tidal (h : Local g o c t x) (s : Cylinder g) (ht : o.a ≤ t)
    (a b d e : Boost.Four) : Boost.tidal (pose o t x).jet a b d e =
      (o.n t)^2*Boost.tidal (jet g (site o t x)) a b d e := by
  simp only [Boost.tidal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Boost.block,h.curvature_eq s ht]
  ring

theorem Local.reading_eq (h : Local g o c t x) (s : Cylinder g) (ht : o.a ≤ t)
    {v : Velocity} (hv : v.unit) :
    reading g (site o t x) v = Boost.rest (pose o t x) (lapse o t x) v := by
  rw [Boost.measured hv (pose_valid ht x),← (h.point ht).lapse_eq s ht]
  have he : Boost.observed (pose o t x).jet (Boost.boost v) =
      (o.n t : ℂ)^2 • Boost.observed (jet g (site o t x)) (Boost.boost v) := by
    ext i j : 1
    apply Complex.ext <;>
      simp [Boost.observed,h.tidal s ht,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
  rw [he,smul_smul,Complex.ofReal_mul,mul_pow,mul_inv, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (o.npos ht).ne')),mul_one]
  rfl

theorem Match.force (h : Match g o c t x) (s : Cylinder g) (ht : o.a ≤ t) (v : Velocity)
    (i : Axis) : acceleration (pose o t x).rates v i =
      o.n t*acceleration (rates g (site o t x)) v i := by
  simp only [acceleration,contract,h.gamma_eq s ht]
  ring

theorem lift (s : Cylinder g) (hu : Geodesic o θ u)
    (c x y : ℝ) : ∃ ξ η : ℝ → ℝ, ξ 0 = x ∧ η 0 = y ∧
    ∀ t ≥ 0, Match g o c t (θ t) → FallAt g o.T ξ η θ (proper o θ u) u t := by
  obtain ⟨ξ,η,hx,hy,hv⟩ := hu.lift c x y
  refine ⟨ξ,η,hx,hy,fun t ht hm => ?_⟩
  obtain ⟨hξ,hη,hθ,hτ⟩ := hv t ht
  have ht' := hu.zero.le.trans ht
  let d := {direction o c θ u t with o := o.n t}
  refine ⟨hu.unit t ht,d,rate o θ u t,?_⟩
  rw [show radius (o.T t,θ t) = site o t (θ t) by simp [radius,site,o.area_eq ht']]
  refine ⟨hu.rate_pos ht,o.npos ht',o.dT ht',hξ,hη,hθ,hτ,?_,?_⟩
  · intro i
    rw [hm.coframe s ht' d rfl]
    exact hu.frame ht c i
  · intro i
    convert! hu.law t ht i using 1
    rw [rate,← hm.lapse_eq s ht',hm.force s ht']
    have := Npos g (show 0 < (site o t (θ t)).1 from o.rpos ht')
    field_simp

theorem fall (s : Cylinder g) (h : patch (s.solution A) o c θ) (hu : Geodesic o θ u)
    (x y : ℝ) : ∃ ξ η : ℝ → ℝ, ξ 0 = x ∧ η 0 = y ∧ Fall g o.T ξ η θ (proper o θ u) u := by
  obtain ⟨ξ,η,hx,hy,hv⟩ := lift s hu c x y
  exact ⟨ξ,η,hx,hy,fun t ht => hv t ht
    ((from_patch s h (hu.zero.le.trans ht)).point (hu.zero.le.trans ht))⟩

theorem measures (s : Cylinder g) (h : patch (s.solution A) o c θ) (hu : Geodesic o θ u)
    (ht : 0 ≤ t) :
    reading g (radius (o.T t,θ t)) (u t) =
      Boost.rest (pose o t (θ t)) (lapse o t (θ t)) (u t) := by
  have ht' := hu.zero.le.trans ht
  rw [show radius (o.T t,θ t) = site o t (θ t) by simp [radius,site,o.area_eq ht']]
  exact (from_patch s h ht').reading_eq s ht' (hu.unit t ht)

end
end Tidal.Vacuum
