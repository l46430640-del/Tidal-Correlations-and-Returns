import Tidal.Flux.Tail

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! On the zero section the two roots of the density constraint are
resolved on a scale smaller than exp(-M T/log(T)^2) for every fixed M. -/

def Xi (T : ℝ) := T / log T^2
def contrast (x : State) :=
  log ((gap x+(State.h x-2*n x))/(gap x-(State.h x-2*n x)))

variable {x : State} {b : ℕ} {C D M : ℝ}

theorem gap_strict (hz : x 1 = 0) : |State.h x-2*n x| < gap x := by
  have hp : 0 < φ x := exp_pos _
  exact lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _) (by
    rw [sq_abs]; linarith only [(gap_sq hz).2.1,hp])

theorem contrast_lower (hz : x 1 = 0) :
    2*log (gap x) - x 4 ≤ |contrast x| := by
  have hg := gap_strict hz
  have hu := (abs_nonneg _).trans_lt hg
  have hv := abs_lt.mp hg
  have h1 : 0 < gap x+(State.h x-2*n x) := by linarith
  have h2 : 0 < gap x-(State.h x-2*n x) := by linarith
  have he : φ x = (gap x+(State.h x-2*n x))*(gap x-(State.h x-2*n x)) := by
    linarith only [(gap_sq hz).2.1]
  have ht : log (φ x) = x 4 := log_exp _
  rw [he, log_mul h1.ne' h2.ne'] at ht
  rw [contrast,log_div h1.ne' h2.ne']
  rcases le_total 0 (State.h x-2*n x) with hd|hd
  · exact le_abs_self _ |>.trans' (by
      linarith only [ht,log_le_log hu (le_add_of_nonneg_right hd)])
  exact neg_le_abs _ |>.trans' (by linarith only [ht,log_le_log hu (show gap x ≤ gap x-(State.h x-2*n x) by linarith)])

theorem Envelope.enlarge (h : Envelope C b x) (hd : C ≤ D) : Envelope D b x := by
  have hs := scale_pos b
  have hw := width_pos b
  exact ⟨h.time,h.density,h.energy.trans (by gcongr),h.twist.trans (by gcongr)⟩

theorem deep (hb : Ready b) (hc : 1 ≤ C) (hx : x 1 = 0) (h : Envelope C b x)
    (hq : Clear b x) (hh : x ∉ hot C b) :
    C*Xi (x 0) ≤ -(x 4) ∧ C*Xi (x 0) ≤ |contrast x| := by
  have hu : 64*C*scale b/width b^2 < |x 4| :=
    lt_of_not_ge fun he => hh ⟨hx,h,h.p,he⟩
  have hs := scale_pos b
  have hw := width_pos b
  have ht : 4*C*penalty b < -(x 4) := by
    rcases lt_abs.mp hu with hh|hh
    · have hl := h.log_high hc
      exfalso
      apply hh.not_ge
      refine hl.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      gcongr
      linarith
    rwa [show 4*C*penalty b = 64*C*scale b/width b^2 by unfold penalty; ring]
  have hp : 0 ≤ C := by linarith
  have hl : C*Xi (x 0) ≤ C*penalty b := mul_le_mul_of_nonneg_left
    (by rw [show Xi (x 0) = 2*(x 0/(2*log (x 0)^2)) by unfold Xi; ring]
        exact h.time.penalty_le hb.index) hp
  have hg := log_le_log (mul_pos (cut_pos b) (radius_pos b)) (root_gap hx hq.toQuiet hq.gap)
  have he : -3*penalty b ≤ 2*log (gap x) := by
    linarith only [hg,hb.absorb,show 64*scale b/width b^2 = 4*penalty b by unfold penalty; ring]
  have hp' : penalty b ≤ C*penalty b :=
    le_mul_of_one_le_left (zero_le_one.trans (penalty_one _)) hc
  exact ⟨by linarith only [hl,hp',ht,penalty_one b],
    le_trans (by linarith only [hl,hp',ht,he]) (contrast_lower hx)⟩

def Deep (x : State) :=
  ∀ M : ℝ, ∀ᶠ t in atTop, flow t x 1 = 0 →
    M*Xi (flow t x 0) ≤ -(flow t x 4) ∧ M*Xi (flow t x 0) ≤ |contrast (flow t x)|

theorem Typical.deep (h : Typical x) (ha : Active x) : Deep x := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  obtain ⟨C,hC,hs⟩ := flow_tail h ha
  intro M
  obtain ⟨D,hD⟩ := exists_nat_gt (max (C:ℝ) M)
  obtain ⟨hd,hm⟩ := max_lt_iff.mp hD
  have hd' := hC.trans hd.le
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.2.1 D hd')
  filter_upwards [hs,eventually_ge_atTop (0:ℝ),o.T_atTop.eventually
    (eventually_ge_atTop (scale k))] with t ht ht' hv hz
  obtain ⟨b,hb⟩ := band_exists ht.1
  obtain ⟨hr,hc,hz'⟩ := ht.2 _ hb
  have h0' : scale k ≤ flow t x 0 := by rw [path h0 he ht']; exact hv
  have hx := (hk b (hb.index h0') t ht').2.1
  have hu := Flux.deep hr hd' hz (hc.enlarge hd.le) (hz' hz) hx
  have hw := mul_le_mul_of_nonneg_right hm.le
    (div_nonneg (zero_le_one.trans ht.1) (sq_nonneg (log (flow t x 0))))
  exact ⟨hw.trans hu.1,hw.trans hu.2⟩

theorem deep_ae (T : ℝ) : ∀ᵐ u ∂volume, Active (fill 0 T u) → Deep (fill 0 T u) := by
  filter_upwards [slice 0 T typical_ae one_pos] with u hu ha
  let x := fill 0 T u
  obtain ⟨v,hv,hh⟩ := hu (exp_pos _).ne'
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  have hu : Active (flow v x) := by unfold x; rw [path h0 he hv.1.le]; exact active_chart h0 hv.1.le
  intro M
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hh.deep hu M)
  filter_upwards [eventually_ge_atTop (max v (t+v))] with z hz
  have h := ht (z-v) (by linarith [(max_le_iff.mp hz).2])
  rwa [← flow_add _ (sub_nonneg.mpr (max_le_iff.mp hz).1) hv.1.le,sub_add_cancel] at h

def densityLine (x : State) (l : ℝ) : State := ![x 0,x 1,x 2,l,x 4]

theorem denergy (x : State) :
    HasDerivAt (fun l => State.h (densityLine x l)) (2*n x-State.h x) (x 3) := by
  have hd := hasDerivAt_exp (x 3)
  have hh := hd.add ((hasDerivAt_const (x 3) ((x 2)^2+j x^2+φ x)).div (hd.const_mul 4)
    (by change 4*exp (x 3) ≠ 0; positivity))
  convert! hh using 1
  unfold State.h n
  field_simp
  ring

theorem dreading (hz : x 1 = 0) :
    HasDerivAt (fun l => reading (densityLine x l))
      (reading x*(State.h x-2*n x)/gap x) (x 3) := by
  have hl : densityLine x (x 3) = x := by ext i; fin_cases i <;> rfl
  have hp : 0 < φ x := exp_pos _
  have hq : 0 < State.h x^2-speed x^2 := by
    rw [← (gap_sq hz).1,(gap_sq hz).2.1]
    positivity
  have hd := denergy x
  have hg := ((hd.pow 2).sub_const (speed x^2)).sqrt (by
    change State.h (densityLine x (x 3))^2-speed x^2 ≠ 0
    rw [hl]
    exact hq.ne')
  have hr := (hasDerivAt_const (x 3) (speed x)).div (hd.add hg) (by
    change State.h (densityLine x (x 3))+√(State.h (densityLine x (x 3))^2-speed x^2) ≠ 0
    rw [hl]
    exact (add_pos (hpos x) (sqrt_pos.mpr hq)).ne')
  convert! hr using 1
  simp only [Pi.pow_apply,Pi.add_apply,hl,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have := hpos x
  unfold reading phaseR gap
  field_simp
  ring

theorem contrast_tanh (hz : x 1 = 0) :
    tanh (contrast x/2) = (State.h x-2*n x)/gap x := by
  have hg := gap_strict hz
  have hu := (abs_nonneg _).trans_lt hg
  have hv := abs_lt.mp hg
  have h1 : 0 < gap x+(State.h x-2*n x) := by linarith
  have h2 : 0 < gap x-(State.h x-2*n x) := by linarith
  have he : exp (contrast x/2)^2 = (gap x+(State.h x-2*n x))/(gap x-(State.h x-2*n x)) := by
    rw [sq,← exp_add,add_halves,contrast,exp_log (div_pos h1 h2)]
  rw [tanh_eq,exp_neg]
  field_simp at he ⊢
  linarith only [he]

end
end Tidal.Flux
