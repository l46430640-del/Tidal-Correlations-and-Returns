import Tidal.Instant.Elapsed

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! A version independent of the velocity. The product of
the two majorants controls the square of the lapse.
Apply the arithmetic-geometric mean inequality before
integrating and optimize the constant afterwards. -/

variable {o : Orbit} {a : Mark} {p : ℝ → Plane} {C t u σ θ K : ℝ}

theorem lapse_sq (ht : o.a ≤ t) (θ : ℝ) :
    lapse o t θ^2 ≤ o.R t*(beam o 1 t+beam o (-1) t) := by
  have he : lapse o t θ = o.R t*base o t θ := by unfold lapse Frame.base; ring
  have hh : lapse o t θ^2 = o.R t*both o t θ := by rw [both,he]; ring
  rw [hh,decompose ht]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (beam_pos ..).le (share (by simp) _).2)
    (mul_le_of_le_one_right (beam_pos ..).le (share (by simp) _).2)) (o.rpos ht).le

theorem lapse_le (h : Tail o C) (ht : o.a ≤ t) (θ : ℝ) {k : ℝ} (hk : 0 < k) :
    2*lapse o t θ ≤ k*(o.T t^4*(beam o 1 t+beam o (-1) t))+o.n t*o.R t/k := by
  have hb := add_pos (beam_pos o 1 t) (beam_pos o (-1) t)
  have hr := o.rpos ht
  have hn := o.npos ht
  have hh : 1 ≤ o.n t*o.T t^4 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (h.coarse _ ht)
      (one_le_pow₀ (h.rough _ ht).time.le)
  have hm := (lapse_sq ht θ).trans (le_mul_of_one_le_left (mul_pos hr hb).le hh)
  rw [← sq_le_sq₀ (mul_pos two_pos (lapse_pos ht _)).le (by positivity)]
  have he : (k*(o.T t^4*(beam o 1 t+beam o (-1) t)))*(o.n t*o.R t/k) =
      o.n t*o.T t^4*(o.R t*(beam o 1 t+beam o (-1) t)) := by field_simp
  linarith only [hm,he,sq_nonneg (k*(o.T t^4*(beam o 1 t+beam o (-1) t))-o.n t*o.R t/k)]

theorem universal {θ : ℝ → ℝ} {v : ℝ → Velocity} (h : Tail o C)
    (hv : Geodesic o θ v) (ht : 0 ≤ t) (hl : 32 ≤ o.T t) :
    Duration.left o θ v t ≤ √(o.R t*major o 1 t) := by
  have ha := hv.zero.le.trans ht
  have hm := major_pos ha hl le_rfl
  have hr := o.rpos ha
  let k := √(o.R t*major o 1 t)/major o 1 t
  have hk : 0 < k := by unfold k; positivity
  let f (u) := k*major o 1 u+o.R u/k
  have he : f t = 2*√(o.R t*major o 1 t) := by
    unfold f k
    field_simp
    nlinarith only [sq_sqrt (mul_pos hr hm).le]
  rw [← mul_le_mul_iff_right₀ two_pos,← he]
  apply le_of_tendsto (((Duration.finishes h hv).1.sub_const (proper o θ v t)).const_mul 2)
  filter_upwards [eventually_ge_atTop t] with u hu
  have hh := variation (f := fun x => 2*proper o θ v x) (g := f) hu (by
    intro x hx
    have hi := ha.trans hx.1
    obtain ⟨d,hd,hb⟩ := dmajor hi (hl.trans (o.T_le ha hx.1)) le_rfl
    refine ⟨_,_,(hv.dproper (ht.trans hx.1)).const_mul 2,
      (hd.const_mul k).add (((o.flow _ hi).hR).div_const k),?_⟩
    have hv' := Velocity.spatial (hv.unit x (ht.trans hx.1))
    rw [abs_of_pos (mul_pos two_pos (hv.rate_pos (ht.trans hx.1)))]
    refine (mul_le_mul_of_nonneg_left (div_le_self (lapse_pos hi _).le hv'.1) two_pos.le).trans ?_
    rw [neg_mul,neg_div]
    linarith only [lapse_le h hi (θ x) hk,mul_le_mul_of_nonneg_left hb hk.le])
  have hz := major_pos (ha.trans hu) (hl.trans (o.T_le ha hu)) le_rfl
  have hy := o.rpos (ha.trans hu)
  have hf : 0 ≤ f u := by unfold f; positivity
  rw [abs_sub_comm] at hh
  linarith only [hf,(le_abs_self _).trans hh]

end
end Tidal.Instant
