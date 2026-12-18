import Tidal.Rest.Residual
import Tidal.Rest.Integral

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! Work with the logarithm of each beam. Its derivative is
approximately constant; exponentiation on the negative half
line does not magnify the error. -/

def elapsed (o : Orbit) (t u : ℝ) := o.h t*(u-t)

theorem elapsed_end {o : Orbit} {t : ℝ} (ht : o.a ≤ t) (X : ℝ) :
    elapsed o t (endAt o X t) = X/32 := by
  have hh := o.hpos ht
  rw [elapsed,endAt,add_sub_cancel_left]
  field_simp

theorem exp_stable {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |exp a-exp b| ≤ |a-b| := by
  have h (x y : ℝ) (hx : x ≤ 0) : exp x-exp y ≤ |x-y| := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [exp_sub,mul_div_cancel₀ _ (exp_pos x).ne'] at he
    linarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le,
      mul_le_of_le_one_left (abs_nonneg (x-y)) (exp_le_one_iff.mpr hx)]
  have hh := h b a hb
  rw [abs_sub_comm b] at hh
  exact abs_le.mpr ⟨by linarith only [hh], h a b ha⟩

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {k x : ι → ℝ} {δ ε σ : ℝ} {H K X : s.K}

structure Fit (s : Scale ι) (o : Orbit) (θ : ℝ → ℝ) (t k x : ι → ℝ)
    (H K X : s.K) (ε : ℝ) : Prop where
  sign : |ε| = 1
  range : ∀ᶠ i in s.u, Range (k i) (x i)
  radius : Read s k K
  ratio : Read s x X
  speed : Read s (fun i => o.p (t i)) (2*s.embed ε*K*H)
  tilt : Read s (fun i => Frame.tilt (o.s (t i)) (θ (t i))) (s.embed ε*X)

def logProfile (o : Orbit) (σ t : ℝ) := log (profile o σ t)

theorem dlogProfile {o : Orbit} {t : ℝ} (ht : o.a ≤ t) (σ : ℝ) :
    HasDerivAt (logProfile o σ) (-(slope o σ t)) t := by
  simpa only [mul_div_cancel_right₀ _ (profile_pos ht σ).ne'] using!
    (dsingle ht σ).log (profile_pos ht σ).ne'

namespace Fit
variable (f : Fit s o θ t k x H K X ε) (r : Local s o t H)
include f r

theorem logs (hu : Beyond s o t u) (σ : ℝ) :
    Read s (fun i => (logProfile o σ (u i)-logProfile o σ (t i))-
      law (k i) (σ*ε) (elapsed o (t i) (u i))) 0 := by
  let d (i) := -(2-2*(σ*ε)*k i)*o.h (t i)
  have hd := (((Read.two s).sub (((Read.two s).mul ((Read.const s σ).mul
    (Read.const s ε))).mul f.radius)).neg).mul r.sound
  have hh := r.change (f := fun i w => logProfile o σ w-d i*w)
    (g := fun i w => -(slope o σ w)-d i) hu (by
      filter_upwards [r.starts] with i hi w hw
      simpa using! (dlogProfile (hi.active.trans hw.1) σ).sub ((hasDerivAt_id' w).const_mul (d i)))
    (by
      intro y hy
      have he := ((Read.two s).mul (r.energy hy)).sub
        ((Read.const s σ).mul (r.speed hy f.speed))
      exact he.neg.eq_of_sub hd (by ring))
  refine hh.congr (.of_forall fun i => ?_)
  unfold elapsed law d; ring

end Fit

end
end Tidal.Rest
