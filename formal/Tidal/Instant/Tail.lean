import Tidal.Instant.Beam

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! A global majorant. The factor T^4 absorbs the worst case
of the polynomial lower bound for the particle momentum. -/

def tail (o : Orbit) (σ t : ℝ) := beam o σ t / o.h t
def extra (o : Orbit) (σ t : ℝ) := tail o σ t * o.T t^4
def major (o : Orbit) (K t : ℝ) := 4*K*(extra o 1 t+extra o (-1) t)

def elapsed (o : Orbit) (a : Mark) (p : ℝ → Plane) :=
  proper o (fun t => p t 0) (velocity o a p)

def remaining (o : Orbit) (a : Mark) (p : ℝ → Plane) :=
  Duration.left o (fun t => p t 0) (velocity o a p)

def intensity (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :=
  Particle.rate o (fun t => p t 0) (velocity o a p) t

variable {o : Orbit} {a : Mark} {p : ℝ → Plane} {C t u σ θ K : ℝ}

theorem dtail (ht : o.a ≤ t) (hσ : |σ| = 1) :
    ∃ d, HasDerivAt (tail o σ) d t ∧ d ≤ -(3/8)*beam o σ t := by
  have hh := o.hpos ht
  refine ⟨_,(dbeam ht σ).div (o.dh ht) hh.ne',?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (strict ht hσ) (beam_pos o σ t).le]

theorem dextra (ht : o.a ≤ t) (hσ : |σ| = 1) (hl : 32 ≤ o.T t) :
    ∃ d, HasDerivAt (extra o σ) d t ∧ d ≤ -(1/4)*beam o σ t*o.T t^4 := by
  obtain ⟨d,hd,he⟩ := dtail ht hσ
  refine ⟨_,hd.mul ((o.dT ht).pow 4),?_⟩
  have hh := o.hpos ht
  have hp := beam_pos o σ t
  have hT : 0 < o.T t := by linarith
  have hb : beam o σ t / o.h t * o.n t ≤ beam o σ t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hh]
    exact mul_le_mul_of_nonneg_left (o.n_lt ht).le hp.le
  simp only [Nat.cast_ofNat,show 4-1 = (3:ℕ) by decide,tail]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hT.le 4),
    mul_le_mul_of_nonneg_right hb (pow_nonneg hT.le 3),
    mul_le_mul_of_nonneg_left hl (mul_pos hp (pow_pos hT 3)).le]

theorem dmajor (ht : o.a ≤ t) (hl : 32 ≤ o.T t) (hK : 1 ≤ K) :
    ∃ d, HasDerivAt (major o K) d t ∧
      d ≤ -(K*o.T t^4)*(beam o 1 t+beam o (-1) t) := by
  obtain ⟨x,hx,he⟩ := dextra ht (by simp : |(1:ℝ)| = 1) hl
  obtain ⟨y,hy,hf⟩ := dextra ht (by simp : |(-1:ℝ)| = 1) hl
  exact ⟨_,(hx.add hy).const_mul _,by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add he hf) (zero_le_one.trans hK)]⟩

theorem major_pos (ht : o.a ≤ t) (hl : 32 ≤ o.T t) (hK : 1 ≤ K) :
    0 < major o K t := by
  have := o.hpos ht
  have := beam_pos o 1 t
  have := beam_pos o (-1) t
  have := zero_lt_one.trans_le hK
  have : 0 < o.T t := by linarith
  unfold major extra tail
  positivity

theorem intensity_eq (_ht : o.a ≤ t) (a : Mark) (p : ℝ → Plane) :
    intensity o a p t = both o t (p t 0)/packet o a p t := by
  simp only [intensity,Particle.rate,both,Particle.velocity,frameAt,packet,div_div_eq_mul_div]

theorem covered (ht : o.a ≤ t) (hp : 1 ≤ K*o.T t^4*packet o a p t) :
    intensity o a p t ≤ K*o.T t^4*(beam o 1 t+beam o (-1) t) := by
  have hw : 0 < packet o a p t := W_pos _ _ _ (back_good ht)
  have hh : both o t (p t 0) ≤ beam o 1 t+beam o (-1) t := by
    rw [decompose ht]
    exact add_le_add (mul_le_of_le_one_right (beam_pos ..).le (share (by simp) _).2)
      (mul_le_of_le_one_right (beam_pos ..).le (share (by simp) _).2)
  rw [intensity_eq ht,div_le_iff₀ hw,mul_right_comm]
  exact hh.trans (le_mul_of_one_le_left ((both_pos ht _).le.trans hh) hp)

theorem Traveller.tail_bound (h : Traveller o a p C) :
    ∃ K ≥ 1, ∀ᶠ t in atTop, remaining o a p t ≤ major o K t := by
  obtain ⟨K,hK,hp⟩ := h.away
  obtain ⟨b,hb⟩ := eventually_atTop.mp hp
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 0,
    o.T_atTop.eventually (eventually_ge_atTop 32)] with t ht h0 hl
  have he := (Duration.finishes h.tail h.flight.projects).1.sub_const (elapsed o a p t)
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop t] with u hu
  have ha := h.flight.zero.le.trans h0
  have hm := variation (f := elapsed o a p) (g := major o K) hu (by
    intro x hx
    have hi := ha.trans hx.1
    obtain ⟨d,hd,hh⟩ := dmajor hi (hl.trans (o.T_le ha hx.1)) hK
    refine ⟨_,_,h.flight.projects.dproper (h0.trans hx.1),hd,?_⟩
    rw [abs_of_pos (h.flight.projects.rate_pos (h0.trans hx.1))]
    exact (covered hi (hb _ (ht.trans hx.1))).trans (by linarith only [hh]))
  rw [abs_sub_comm] at hm
  exact ((le_abs_self _).trans hm).trans (sub_le_self _
    (major_pos (ha.trans hu) (hl.trans (o.T_le ha hu)) hK).le)

end
end Tidal.Instant
