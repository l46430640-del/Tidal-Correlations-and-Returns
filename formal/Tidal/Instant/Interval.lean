import Tidal.Instant.Depth

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! Freeze the motion only until H(t) (u-t) = X/32.
The terminal estimate below will not require a frozen tail. -/

open Flux

def endAt (o : Orbit) (X t : ℝ) := t+X/(32*o.h t)

structure Start (o : Orbit) (X t : ℝ) : Prop where
  active : o.a ≤ t
  pos : 0 < X
  large : X ≤ o.T t
  center : |o.s t| ≤ X/8
  cool : logTwist o t ≤ -(3*X/4)

variable {a : Train} {j : ℕ} {t u v C X : ℝ} {o : Orbit}

theorem begin_late (C : ℝ) : ∀ᶠ T in atTop, ∀ (a : Train) j t, a.T j = T →
    Window a j t C → Start a.o (Xi T) t := by
  filter_upwards [xi_top.eventually (eventually_gt_atTop 0),
    xi_top.eventually (eventually_ge_atTop (8*log 4)),cheaper,
    dominates 2 8,dominates 5 (2048*C)] with T h0 h1 h2 h3 h4 a j t he w
  have ha := w.area
  have hc := w.close
  have ht := twist_near w
  rw [he] at ha hc ht
  exact ⟨active w.arc,h0,by linarith [(abs_le.mp ha).1],by linarith,by linarith⟩

namespace Start
variable (h : Start o X t)
include h

theorem next : t < endAt o X t :=
  lt_add_of_pos_right _ (div_pos h.pos (mul_pos (by norm_num) (o.hpos h.active)))

theorem width (hu : u ∈ Icc t (endAt o X t)) :
    |u-t| *o.h t ≤ X/32 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1),← le_div_iff₀ (o.hpos h.active),div_div]
  have hh := hu.2
  unfold endAt at hh
  linarith

theorem sweep (hu : u ∈ Icc t (endAt o X t)) :
    |o.s u| ≤ X/4 ∧ logTwist o u ≤ -(X/2) := by
  have hs := h.active
  have hp := h.width hu
  have hr (v) (hv : v ∈ uIcc t u) : o.a ≤ v ∧ o.h v ≤ o.h t := by
    rw [uIcc_of_le hu.1] at hv
    exact ⟨hs.trans hv.1,o.h_le hs hv.1⟩
  obtain ⟨r,hr',he⟩ := mean (t := t) (u := u)
    (fun y hy => (o.flow y (hr y hy).1).hs)
  obtain ⟨w,hw,hf⟩ := mean (t := t) (u := u)
    (fun y hy => dlogTwist (hr y hy).1)
  have hh := congrArg abs he
  have hi := congrArg abs hf
  simp only [abs_mul] at hh hi
  have hl := (o.p_lt (hr _ hr').1).le.trans (hr _ hr').2
  have hl' : |4*o.n w-2*o.h w| ≤ 2*o.h t := by
    have := (hr _ hw).1
    rw [abs_le]
    constructor <;> linarith only [o.npos this,o.n_lt this,(hr _ hw).2]
  constructor
  · linarith only [h.center,h.pos,hp,hh,abs_sub_abs_le_abs_sub (o.s u) (o.s t),
      mul_le_mul_of_nonneg_left hl (abs_nonneg (u-t))]
  linarith only [h.cool,h.pos,hp,hi,le_abs_self (logTwist o u-logTwist o t),
    mul_le_mul_of_nonneg_left hl' (abs_nonneg (u-t))]

theorem walls (hu : u ∈ Icc t (endAt o X t)) :
    o.R u ≤ exp (-(X/2)) ∧ |o.j u| ≤ exp (-(X/2)) ∧
    upperWall o u ≤ exp (-(X/2)) ∧ o.φ u ≤ exp (-(X/2)) := by
  have ht := h.active.trans hu.1
  have ha := h.large.trans (o.T_le h.active hu.1)
  have hb := h.sweep hu
  have hr := o.area_eq ht
  have hw : upperWall o u ≤ exp (-(X/2)) := by
    unfold upperWall
    rw [← hr]
    calc
      _ ≤ exp (-o.T u)*exp |o.s u| := by
        gcongr
        rw [cosh_eq]
        linarith only [exp_le_exp.mpr (le_abs_self (o.s u)),exp_le_exp.mpr (neg_le_abs (o.s u))]
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith [h.pos,hb.1])
  have hs : |sinh (o.s u)| ≤ cosh (o.s u) := by
    rw [abs_le,sinh_eq,cosh_eq]
    constructor <;> linarith [exp_pos (o.s u),exp_pos (-o.s u)]
  have hz := exp_le_exp.mpr hb.2
  rw [logTwist,exp_log (o.φpos ht)] at hz
  rw [← hr,Orbit.j,abs_mul,abs_of_pos (o.rpos ht)]
  exact ⟨exp_le_exp.mpr (by linarith [h.pos]),
    (mul_le_mul_of_nonneg_left hs (o.rpos ht).le).trans hw,hw,hz⟩

end Start

end
end Tidal.Instant
