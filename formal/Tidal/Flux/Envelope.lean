import Tidal.Flux.Low
import Tidal.Phase.Budget

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Pathwise consequences of the first flux. The constants of the
virial inequality are allowed to depend on the initial point. -/

def Band (b : ℕ) (T : ℝ) := scale b ≤ T ∧ T < 4*scale b

theorem band_exists {T : ℝ} (ht : 1 ≤ T) : ∃ b, Band b T := by
  obtain ⟨b,hb,hb'⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<4)
  rw [pow_succ,mul_comm] at hb'
  exact ⟨b,hb,hb'⟩

theorem scale_mono : StrictMono scale := pow_right_strictMono₀ (by norm_num)

theorem width_mono : Monotone width := fun _ _ h => add_le_add_left (by exact_mod_cast h) _

theorem Band.index {b k : ℕ} {T : ℝ} (h : Band b T) (ht : scale k ≤ T) : k ≤ b :=
  Nat.lt_succ_iff.mp (scale_mono.lt_iff_lt.mp (by
    rw [scale,scale, pow_succ,mul_comm]
    exact ht.trans_lt h.2))

theorem Band.ordered {b k : ℕ} {T U : ℝ} (ht : Band b T) (hu : Band k U)
    (h : T ≤ U) : b ≤ k := hu.index (ht.1.trans h)

theorem width_top : Tendsto width atTop atTop := by
  exact tendsto_atTop_mono (fun b => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono scale_ge width_top

theorem cut_zero : Tendsto cut atTop (𝓝 0) := by
  refine squeeze_zero (fun b => (cut_pos b).le) ?_ (scale_top.const_div_atTop 1)
  intro b
  exact one_div_le_one_div_of_le (scale_pos b) (le_mul_of_one_le_right
    (scale_pos _).le (one_le_pow₀ (width_one _)))

theorem powers (k : ℕ) (C : ℝ) : ∀ᶠ b : ℕ in atTop, C*width b^k < scale b := by
  have hp := log_pos (by norm_num : (1:ℝ)<4)
  filter_upwards [width_top.eventually (Shadow.dominates hp k (4*C))]
    with b hb
  rw [width,mul_add,mul_one,exp_add,exp_log (by norm_num),mul_comm (log _) (b:ℝ),
    exp_nat_mul,exp_log (by norm_num)] at hb
  unfold width scale
  linarith only [hb]

def AvoidLow (x : State) :=
  ∀ C : ℕ, 1 ≤ (C:ℝ) → ∀ᶠ b : ℕ in atTop, ∀ t ≥ 0, flow t x ∉ low C b

variable {o : Orbit} {x : State} {b : ℕ} {s t : ℝ}

theorem path (h0 : o.a = 0) (he : chart o 0 = x) (ht : 0 ≤ t) :
    flow t x = chart o t :=
  State.unique (f := fun u => flow u x) (g := chart o) (flow_zero _) he
    (fun _ h => dflow _ h) (fun _ h => chart_deriv o (h0.le.trans h)) ht

theorem virial_tail (o : Orbit) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop,
      1 ≤ o.T t ∧ |o.s t| ≤ (C:ℝ)*o.T t ∧ o.T t*o.h t ≤ C := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max 2 (4*o.V o.a))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hC
  refine ⟨C,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop o.a,o.T_atTop.eventually (eventually_ge_atTop
    (max 1 (max o.shift (-2*o.shift))))] with t ht h
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  obtain ⟨hc,hd⟩ := max_le_iff.mp hb
  have hv := o.virial ht
  have hs := o.age_le ht
  unfold Orbit.age at hv hs
  exact ⟨ha,by linarith [mul_le_mul_of_nonneg_right h1.le (by linarith : 0 ≤ o.T t)],
    by linarith [mul_le_mul_of_nonneg_right hd (o.hpos ht).le]⟩

theorem normal_envelope (h0 : o.a = 0) (he : chart o 0 = x) (hx : AvoidLow x) :
    ∀ᶠ b : ℕ in atTop, ∀ t ≥ 0, o.T t ≤ 4*scale b → cut b ≤ o.n t := by
  obtain ⟨C,hC,h⟩ := virial_tail o
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and h)
  have hs' := h0.le.trans (hs s le_rfl).1
  filter_upwards [hx C hC,cut_zero.eventually (gt_mem_nhds (o.npos hs'))]
    with b hb hn t ht hT
  by_contra! ht'
  have hst : s ≤ t := le_of_not_gt fun h =>
    lt_irrefl _ (ht'.trans_le (hn.le.trans (o.n_le (h0.le.trans ht) h.le)))
  have hc : ContinuousOn o.n (Icc s t) := fun y hy =>
    (o.flow _ (hs'.trans hy.1)).hn.continuousAt.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hst hc
    (show cut b ∈ Icc (o.n t) (o.n s) from ⟨ht'.le,hn.le⟩)
  obtain ⟨hv,ha,hl,hc⟩ := hs u hu.1
  have hq := hs'.trans hu.1
  apply hb u hv
  rw [path h0 he hv]
  have hh : n (chart o u) = o.n u := exp_log (o.npos hq)
  have hj : State.h (chart o u) = o.h u := by
    rw [State.h,State.j,hh,show R (chart o u) = o.R u from o.area_eq hq,
      show φ (chart o u) = o.φ u from exp_log (o.φpos hq)]
    rfl
  exact ⟨hh.trans hu',zero_lt_one.trans_le ha,(o.T_le hq hu.2).trans hT,hl,by rw [hj]; exact hc⟩

theorem normal_ratio (h0 : o.a = 0) (he : chart o 0 = x) (hx : AvoidLow x) :
    ∀ᶠ t in atTop, ∀ b, Band b (o.T t) → 1 ≤ width b^3*o.T t*o.n t := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (normal_envelope h0 he hx)
  filter_upwards [eventually_ge_atTop (0:ℝ),o.T_atTop.eventually (eventually_ge_atTop
    (scale k))] with t ht hT b hb
  have hu := hk b (hb.index hT) _ ht hb.2.le
  rw [cut,div_le_iff₀ (by have := scale_pos b; have := width_pos b; positivity)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hb.1
    (mul_nonneg (pow_nonneg (width_pos b).le 3) (o.npos (h0.le.trans ht)).le)]

def logTwist (o : Orbit) (t : ℝ) := log (o.φ t)

theorem dlogTwist (ht : o.a ≤ t) :
    HasDerivAt (logTwist o) (4*o.n t-2*o.h t) t := by
  have hd := (o.flow t ht).hφ.log (o.φpos ht).ne'
  rwa [mul_div_cancel_right₀ _ (o.φpos ht).ne'] at hd

theorem twist_increment {L : ℝ} (hs : o.a ≤ s) (ht : s ≤ t)
    (hl : ∀ y ∈ Icc s t, o.h y ≤ L*o.n y) :
    |logTwist o t-logTwist o s| ≤ 2*L*(o.T t-o.T s) := by
  have hi := deriv_compare (f := logTwist o) (g := fun y => 2*L*o.T y) ht fun y hy => by
    have hh := hs.trans hy.1
    exact ⟨_,_,dlogTwist hh,(o.dT hh).const_mul _,by linarith only [hl y hy,o.n_lt hh]⟩
  have hj := deriv_compare (f := fun y => -logTwist o y) (g := fun y => 2*L*o.T y) ht fun y hy => by
    have hh := hs.trans hy.1
    exact ⟨_,_,(dlogTwist hh).neg,(o.dT hh).const_mul _,by linarith only [hl y hy,o.npos hh]⟩
  rw [abs_le]
  constructor <;> linarith

structure Envelope (C : ℝ) (b : ℕ) (x : State) : Prop where
  time : Band b (x 0)
  density : cut b ≤ n x
  energy : State.h x ≤ C/scale b
  twist : |x 4| ≤ C*scale b*width b^3

theorem chart_n (ht : o.a ≤ t) : n (chart o t) = o.n t := exp_log (o.npos ht)

theorem chart_h (ht : o.a ≤ t) : State.h (chart o t) = o.h t := by
  rw [State.h,State.j,chart_n ht,show R (chart o t) = o.R t from o.area_eq ht,
    show φ (chart o t) = o.φ t from exp_log (o.φpos ht)]
  rfl

theorem envelope (h0 : o.a = 0) (he : chart o 0 = x) (hx : AvoidLow x) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t in atTop, ∀ b, Band b (o.T t) → Envelope C b (chart o t) := by
  obtain ⟨K,hK,h⟩ := virial_tail o
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (h.and (normal_ratio h0 he hx)))
  obtain ⟨D,hD⟩ := exists_nat_gt (8*(K:ℝ)+|logTwist o s|)
  have hd : (K:ℝ) ≤ D := by linarith [abs_nonneg (logTwist o s)]
  refine ⟨D,hK.trans hd,?_⟩
  have hs' := hs s le_rfl
  have hs0 := h0.le.trans hs'.1
  obtain ⟨m,hm⟩ := eventually_atTop.1 (normal_envelope h0 he hx)
  filter_upwards [eventually_ge_atTop s,o.T_atTop.eventually (eventually_ge_atTop (scale m))]
    with t ht htm b hb
  have ht' := hs t ht
  have hT := ht'.2.1.1
  have hv := hs0.trans ht
  have hw := width_pos b
  have hb' := scale_pos b
  have hr (y : ℝ) (hy : y ∈ Icc s t) : o.h y ≤ (K*width b^3)*o.n y := by
    obtain ⟨_,⟨hu,_,hz⟩,hn⟩ := hs y hy.1
    obtain ⟨k,hk⟩ := band_exists hu
    have he' : 1 ≤ width b^3*o.T y*o.n y := by
      have hm := width_mono (hk.ordered hb (o.T_le (hs0.trans hy.1) hy.2))
      exact (hn _ hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (width_pos k).le hm 3)
          (by linarith)) (o.npos (hs0.trans hy.1)).le)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < o.T y)
    linarith only [hz,mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (K:ℝ))]
  have hh := twist_increment hs0 ht hr
  have hS := hs'.2.1.1
  have hW : 1 ≤ scale b*width b^3 :=
    one_le_mul_of_one_le_of_one_le (scale_one _) (one_le_pow₀ (width_one _))
  refine ⟨hb,?_,?_,?_⟩
  · rw [chart_n hv]
    exact hm b (hb.index htm) t ht'.1 hb.2.le
  · rw [chart_h hv,le_div_iff₀ hb']
    linarith only [hd,ht'.2.1.2.2,mul_le_mul_of_nonneg_right hb.1 (o.hpos hv).le]
  · change |logTwist o t| ≤ _
    have hu := abs_sub_le (logTwist o t) (logTwist o s) 0
    rw [sub_zero,sub_zero] at hu
    linarith only [hu,hh,
      mul_le_mul_of_nonneg_left (show o.T t-o.T s ≤ 4*scale b by linarith [hb.2])
        (by positivity : 0 ≤ (K:ℝ)*width b^3),mul_le_mul_of_nonneg_right hD.le
          (by positivity : 0 ≤ scale b*width b^3),mul_le_mul_of_nonneg_left hW
            (abs_nonneg (logTwist o s))]

end
end Tidal.Flux
