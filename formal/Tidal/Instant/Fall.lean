import Tidal.Instant.Tail

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! Exponential loss over the layer. The monotonicity of H
lets us use its value at the far end throughout. -/

theorem drop {o : Orbit} {σ t X : ℝ} (r : Start o X t) (hσ : |σ| = 1)
    (hh : o.h t/2 < o.h (endAt o X t)) :
    exponent o σ (endAt o X t)-exponent o σ t ≤ -(3/512*X) := by
  let u := endAt o X t
  have ht := o.hpos r.active
  have he := mean (f := exponent o σ) (g := fun w => -(decay o σ w))
    (t := t) (u := u) (by
      intro w hw
      rw [uIcc_of_le r.next.le] at hw
      exact dexponent (r.active.trans hw.1) _)
  rw [uIcc_of_le r.next.le] at he
  obtain ⟨w,hw,hd⟩ := he
  have ha := r.active.trans hw.1
  have hl : 3/16*o.h t ≤ decay o σ w := by
    linarith only [o.h_le ha hw.2,hh,bound ha hσ]
  apply hd.le.trans
  calc
    _ ≤ (endAt o X t-t)*(-(3/16*o.h t)) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hl) (sub_nonneg.mpr r.next.le)
    _ = _ := by unfold endAt; field_simp; ring

theorem positive_share {σ θ δ : ℝ} (hσ : |σ| = 1) (hd : 0 < δ)
    (hs : δ ≤ |sin θ|) : δ^2/4 ≤ factor σ θ := by
  have hh : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have he := pow_le_pow_left₀ hd.le hs 2
  rw [sq_abs] at he
  unfold factor
  linarith only [he,sq_nonneg (1-σ*cos θ),sin_sq_add_cos_sq θ,
    congrArg (· * cos θ^2) hh]

def baseRate (o : Orbit) (p : ℝ → Plane) (t : ℝ) := both o t (p t 0)

theorem single_le {o : Orbit} {σ t : ℝ} (ht : o.a ≤ t) (hσ : |σ| = 1) (θ : ℝ) :
    beam o σ t*factor σ θ ≤ both o t θ := by
  rw [decompose ht θ]
  rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp hσ with h|h
  · rw [h]; exact le_add_of_nonneg_right (mul_nonneg (beam_pos ..).le (share (by simp) _).1)
  rw [h]; exact le_add_of_nonneg_left (mul_nonneg (beam_pos ..).le (share (by simp) _).1)

variable {ι : Type} {s : Scale ι} {o : Orbit} {a : Mark} {p : ℝ → Plane}
  {C : ℝ} {t u : ι → ℝ} {H P n : s.K} {σ δ : ℝ}

theorem fall (r : Local s o t H) (hσ : |σ| = 1) :
    Read s (fun i => beam o σ (edge s (fun _ => o) t i)/beam o σ (t i)) 0 := by
  apply small_iff.mpr
  refine ⟨3/512,by norm_num,?_⟩
  filter_upwards [r.starts,r.sound.half.lt (r.energy r.terminal) (half_lt_self r.pos)]
    with i hi hh
  rw [abs_of_pos (div_pos (beam_pos ..) (beam_pos ..)),beam,beam,← exp_sub,exp_le_exp]
  exact drop hi hσ hh

theorem beam_share (r : Local s o t H) (hu : Beyond s o t u) (hσ : |σ| = 1)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    ∃ b, Read s (fun i => beam o σ (u i)/baseRate o p (t i)) b := by
  refine of_bound s (a := (δ^2/4)⁻¹) ?_
  filter_upwards [r.starts,hu,hs] with i hi he hh
  have hp := both_pos hi.active (p (t i) 0)
  rw [baseRate,abs_of_pos (div_pos (beam_pos ..) hp),div_le_iff₀ hp,← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul (decrease hi.active he.1 hσ) (positive_share hσ hd hh)
    (by positivity) (beam_pos ..).le).trans (single_le hi.active hσ _)

theorem far_beam (r : Local s o t H) (hσ : |σ| = 1)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    Read s (fun i => beam o σ (edge s (fun _ => o) t i)/baseRate o p (t i)) 0 := by
  obtain ⟨_,hb⟩ := beam_share r r.initial hσ hd hs
  have he := (fall r hσ).mul hb
  rw [zero_mul] at he
  exact he.congr (.of_forall fun i => div_mul_div_cancel₀ (beam_pos ..).ne')

theorem distant (p₀ : Traveller o a p C) (r : Local s o t H) (hd : 0 < δ)
    (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|)
    (hu : ∀ᶠ i in s.u, edge s (fun _ => o) t i ≤ u i) :
    Read s (fun i => remaining o a p (u i)/baseRate o p (t i)) 0 := by
  obtain ⟨K,_,hk⟩ := p₀.tail_bound
  obtain ⟨T,hT⟩ := p₀.area r r.terminal
  let v := edge s (fun _ => o) t
  have he {σ : ℝ} (hσ : |σ| = 1) :
      Read s (fun i => extra o σ (v i)/baseRate o p (t i)) 0 := by
    have hl := ((far_beam r hσ hd hs).div (r.energy r.terminal) r.pos.ne').mul (hT.pow 4)
    rw [zero_div,zero_mul] at hl
    exact hl.congr (.of_forall fun i => by simp only [extra,tail,v]; ring)
  have hh := ((Read.four s).mul (Read.const s K)).mul
    ((he (by simp : |(1:ℝ)| = 1)).add (he (by simp : |(-1:ℝ)| = 1)))
  rw [zero_add,mul_zero] at hh
  apply squeezed hh
  filter_upwards [r.starts,hu,(top r r.terminal).eventually hk,
    (top r r.terminal).eventually (eventually_ge_atTop 0)] with i hi hlu hm hv
  have hx : 0 ≤ u i := hv.trans hlu
  have hb : 0 < baseRate o p (t i) := both_pos hi.active _
  have hr : 0 < remaining o a p (u i) := ((Duration.finishes p₀.tail p₀.flight.projects).2 _ hx).1
  rw [abs_of_pos (div_pos hr hb)]
  apply (div_le_div_of_nonneg_right (b := major o K (v i)) _ hb.le).trans
  · apply le_of_eq
    unfold major; ring
  exact ((Duration.order p₀.flight.projects).antitoneOn hv hx hlu).trans hm

end
end Tidal.Instant
