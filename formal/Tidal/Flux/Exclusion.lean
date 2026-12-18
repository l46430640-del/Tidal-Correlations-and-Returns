import Tidal.Flux.Roots

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Absolute bounds at all sufficiently late zeros. -/

variable {b : ℕ} {C c T : ℝ} {x : State}

theorem log_four : 1 ≤ log 4 ∧ log 4 ≤ 3 := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at hl
  have he := log_pow (2:ℝ) 2
  norm_num at he
  exact ⟨by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]⟩

theorem Band.log_bounds (h : Band b T) (hb : 1 ≤ b) :
    width b ≤ 2*Real.log T ∧ Real.log T ≤ 3*width b := by
  have hh := log_le_log (scale_pos b) h.1
  have hl := log_le_log ((scale_pos b).trans_le h.1) h.2.le
  rw [log_mul (by norm_num) (scale_pos _).ne',scale,log_pow] at hl
  rw [scale,log_pow] at hh
  have hg : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  unfold width
  constructor <;> linarith only [hh,hl,hg,log_four.2,
    mul_le_mul_of_nonneg_left log_four.1 (by positivity : 0 ≤ (b:ℝ)),
    mul_le_mul_of_nonneg_left log_four.2 (by positivity : 0 ≤ (b:ℝ))]

def penalty (b : ℕ) := 16*scale b/width b^2

theorem penalty_one (b : ℕ) : 1 ≤ penalty b := by
  have hp := width_pos b
  rw [penalty,le_div_iff₀ (by positivity)]
  linarith [square_width b,scale_pos b]

theorem Band.penalty_le (h : Band b T) (hb : 1 ≤ b) :
    2*(T/(2*log T^2)) ≤ penalty b := by
  have hw := width_pos b
  have hl := (h.log_bounds hb).1
  have hp : 0 < log T := by linarith
  have hh := pow_le_pow_left₀ hw.le hl 2
  rw [penalty,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (scale_pos b).le,
    mul_le_mul_of_nonneg_right h.2.le (sq_nonneg (width b))]

structure Ready (b : ℕ) : Prop where
  index : 1 ≤ b
  small : radius b ≤ 1/48
  spread : 2*width b^12 ≤ scale b

theorem ready : ∀ᶠ b in atTop, Ready b := by
  filter_upwards [eventually_ge_atTop (1:ℕ),width_top.eventually (eventually_ge_atTop 48),
    powers 12 2] with b hb hw hh
  exact ⟨hb,one_div_le_one_div_of_le (by norm_num) (hw.trans
    (le_self_pow₀ (width_one _) (by decide))),hh.le⟩

theorem radius_pos (b : ℕ) : 0 < radius b := by unfold radius width; positivity

theorem Ready.absorb (hb : Ready b) :
    -(64*scale b/width b^2) ≤ -(penalty b)+2*log (cut b*radius b) := by
  have hs := scale_pos b
  have hw := width_pos b
  have hr := radius_pos b
  have hc := cut_pos b
  have hl : log (scale b) ≤ 3*width b := (Band.log_bounds
    (show Band b (scale b) from ⟨le_rfl,by linarith⟩) hb.index).2
  have he : log (cut b*radius b) = -(log (scale b)+12*log (width b)) := by
    rw [log_mul hc.ne' hr.ne',cut,radius,log_div one_ne_zero (by positivity),
      log_div one_ne_zero (by positivity),log_mul hs.ne' (by positivity),
      log_pow,log_pow,log_one]
    norm_num
    ring
  have hh : width b ≤ scale b/width b^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ (width_one b) (by decide : 3 ≤ 12),
      hb.spread,hs]
  rw [he,penalty,mul_div_assoc,mul_div_assoc 16]
  linarith only [hh,hl,hw,log_le_sub_one_of_pos hw]

theorem Ready.tiny (hb : Ready b) (ht : x 4 ≤ -(64*scale b/width b^2)) :
    φ x ≤ exp (-(penalty b))*(cut b*radius b)^2 := by
  have hr := radius_pos b
  have hc := cut_pos b
  rw [← log_le_log_iff (show 0 < φ x from exp_pos _) (by positivity),
    show log (φ x) = x 4 from log_exp _,log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_pow]
  push_cast
  exact ht.trans hb.absorb

structure Quiet (b : ℕ) (x : State) : Prop where
  speed : cut b ≤ Flux.speed x
  cold : φ x ≤ exp (-(penalty b))*(cut b*radius b)^2

theorem quiet (hb : Ready b) (hc : 1 ≤ C) (hx : x 1 = 0) (h : Envelope C b x)
    (hs : x ∉ slow C b) (hh : x ∉ hot C b) : Quiet b x := by
  have hv : cut b ≤ speed x := le_of_not_gt (fun hv => hs ⟨hx,h,hv.le,h.twist⟩)
  have hh' : 64*C*scale b/width b^2 < |x 4| :=
    lt_of_not_ge (fun he => hh ⟨hx,h,h.p,he⟩)
  have hw := width_pos b
  have hf (u v : ℝ) (hu : u ≤ v) : u*scale b/width b^2 ≤ v*scale b/width b^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (scale_pos _).le) (sq_nonneg _)
  refine ⟨hv,hb.tiny ?_⟩
  have hl := h.log_high hc
  rcases lt_abs.mp hh' with h1|h1
  · exact False.elim (h1.not_ge (hl.trans (hf _ _ (by linarith))))
  · linarith only [h1,hf 64 (64*C) (by linarith)]

theorem excluded (hb : Ready b) (hx : x 1 = 0) (h : Envelope C b x)
    (hc : Level c) (q : Quiet b x) (h1 : x ∉ near c C b) (h2 : x ∉ near (1/c) C b) :
    radius b ≤ |reading x-c| := by
  have hp := cut_pos b
  have hv := hp.trans_le q.speed
  have hh : φ x ≤ speed x^2*radius b^2 := by
    refine q.cold.trans ((mul_le_of_le_one_left (sq_nonneg _)
      (exp_le_one_iff.mpr (by linarith [penalty_one b]))).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le q.speed 2) (sq_nonneg _)
  by_contra! ht
  rcases near_level hx hv hc (radius_pos b) hb.small hh ht.le with he|he
  · exact h1 ⟨hx,h,he⟩
  exact h2 ⟨hx,h,he⟩

theorem root_gap (hx : x 1 = 0) (q : Quiet b x) (h : radius b ≤ |reading x-1|) :
    cut b*radius b ≤ gap x := by
  have hp := cut_pos b
  have hv := hp.trans_le q.speed
  obtain ⟨hr,_,hu⟩ := reading_eq hx hv
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2.le),neg_sub] at h
  exact (mul_le_mul (q.speed.trans (gap_sq hx).2.2.le) h (radius_pos _).le (hpos x).le).trans hu

theorem separated (hb : Ready b) (hx : x 1 = 0) (h : Band b (x 0)) (q : Quiet b x)
    (hr : radius b ≤ |reading x-1|) :
    1 ≤ (x 0)^2*|State.h x-2*n x| ∧
      tanh (x 0/(2*log (x 0)^2))*gap x ≤ |State.h x-2*n x| := by
  have hg := root_gap hx q hr
  have hp := mul_pos (cut_pos b) (radius_pos b)
  have hh := q.cold.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le hg 2) (exp_pos _).le)
  have he : gap x^2 = |State.h x-2*n x|^2+φ x := by rw [sq_abs]; exact (gap_sq hx).2.1
  obtain ⟨hl,hu⟩ := root_lower (abs_nonneg _) (hp.le.trans hg) he (exp_pos _).le
    hh (penalty_one b) (h.penalty_le hb.index)
  refine ⟨?_,hu⟩
  have hs := scale_pos b
  have hw := width_pos b
  have ha : 1 ≤ scale b^2*(cut b*radius b/2) := by
    rw [cut,radius]
    field_simp
    linarith only [hb.spread]
  exact ha.trans (mul_le_mul (pow_le_pow_left₀ hs.le h.1 2)
    ((div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ)≤2)).trans hl)
    (by positivity) (sq_nonneg _))

end
end Tidal.Flux
