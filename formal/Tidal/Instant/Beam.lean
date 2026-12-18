import Tidal.Instant.Travel

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! Two positive exponentials replace the time quadrature.
The constraint gives a global lower bound for the decay of
each exponential, even through the later transitions. -/

def exponent (o : Orbit) (σ t : ℝ) :=
  -3*o.T t + Flux.logTwist o t + σ*o.s t

def beam (o : Orbit) (σ t : ℝ) := exp (exponent o σ t)
def decay (o : Orbit) (σ t : ℝ) := 2*o.h t-o.n t-σ*o.p t
def factor (σ θ : ℝ) := (1-σ*cos θ)/2
def both (o : Orbit) (t θ : ℝ) := lapse o t θ*base o t θ

variable {o : Orbit} {a : Mark} {p : ℝ → Plane} {C t u σ θ K : ℝ}

theorem both_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < both o t θ :=
  mul_pos (lapse_pos ht θ) (base_pos ht θ)

theorem beam_pos (o : Orbit) (σ t : ℝ) : 0 < beam o σ t := exp_pos _

theorem beam_eq (ht : o.a ≤ t) (σ : ℝ) :
    beam o σ t = o.R t^3*o.φ t*exp (σ*o.s t) := by
  rw [beam,exponent,exp_add,exp_add,Flux.logTwist,exp_log (o.φpos ht),← o.area_eq ht,
    ← exp_nat_mul]
  push_cast
  rw [neg_mul,mul_neg]

theorem both_eq (ht : o.a ≤ t) (θ : ℝ) :
    both o t θ = o.R t^3*o.φ t*cone (o.s t) θ := by
  rw [both,lapse,Frame.base,← root_sq,← sq_sqrt (o.φpos ht).le]
  rw [sqrt_sq (sqrt_nonneg _)]
  ring

theorem decompose (ht : o.a ≤ t) (θ : ℝ) :
    both o t θ = beam o 1 t*factor 1 θ+beam o (-1) t*factor (-1) θ := by
  rw [both_eq ht,beam_eq ht,beam_eq ht,cone,cosh_eq,sinh_eq,factor,factor,one_mul,neg_one_mul]
  ring

theorem polarize (ht : o.a ≤ t) (θ : ℝ) :
    both o t θ*tilt (o.s t) θ =
      beam o 1 t*factor 1 θ-beam o (-1) t*factor (-1) θ := by
  rw [both_eq ht,beam_eq ht,beam_eq ht,tilt,mul_assoc,
    mul_div_cancel₀ _ (cone_pos _ _).ne',cosh_eq,sinh_eq,factor,factor,one_mul,neg_one_mul]
  ring

theorem share (hσ : |σ| = 1) (θ : ℝ) : 0 ≤ factor σ θ ∧ factor σ θ ≤ 1 := by
  have hh : |σ*cos θ| ≤ 1 := by rw [abs_mul,hσ,one_mul]; exact abs_cos_le_one _
  unfold factor
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem dexponent (ht : o.a ≤ t) (σ : ℝ) :
    HasDerivAt (exponent o σ) (-(decay o σ t)) t := by
  convert! (((o.dT ht).const_mul (-3)).add (Flux.dlogTwist ht)).add
      (((o.flow _ ht).hs).const_mul σ) using 1
  unfold decay
  ring

theorem dbeam (ht : o.a ≤ t) (σ : ℝ) :
    HasDerivAt (beam o σ) (-(decay o σ t)*beam o σ t) t := by
  rw [mul_comm]
  exact (dexponent ht σ).exp

theorem identity (ht : o.a ≤ t) (hσ : |σ| = 1) :
    o.h t * decay o σ t - o.j t^2/2 =
      3/8*o.h t^2 + 2*(o.n t-3*o.h t/4)^2 + (o.h t-σ*o.p t)^2/2 + o.φ t/2 := by
  have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have he := o.constraint ht
  unfold Orbit.e at he
  unfold decay
  linear_combination he/2 - o.p t^2*hs/2

theorem strict (ht : o.a ≤ t) (hσ : |σ| = 1) :
    3/8*o.h t^2 ≤ o.h t * decay o σ t - o.j t^2/2 := by
  rw [identity ht hσ]
  have := o.φpos ht
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_trans
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem bound (ht : o.a ≤ t) (hσ : |σ| = 1) : 3/8*o.h t ≤ decay o σ t := by
  apply le_of_mul_le_mul_left _ (o.hpos ht)
  linarith only [strict ht hσ,sq_nonneg (o.j t)]

theorem decay_pos (ht : o.a ≤ t) (hσ : |σ| = 1) : 0 < decay o σ t :=
  (mul_pos (by norm_num) (o.hpos ht)).trans_le (bound ht hσ)

theorem decrease (ht : o.a ≤ t) (hu : t ≤ u) (hσ : |σ| = 1) :
    beam o σ u ≤ beam o σ t :=
  decreases hu fun _ h => ⟨_,dbeam (ht.trans h.1) σ,
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos (ht.trans h.1) hσ).le)
      (beam_pos ..).le⟩

end
end Tidal.Instant
