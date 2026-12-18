import Tidal.Plateau.Quiet
import Tidal.Dial.Level
import Tidal.Guard.Quadratic
import Tidal.Liouville.Population

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky

-- Kill the two conserved momenta and shoot for zero final transverse momentum.
theorem exceptionalDirection {o : Orbit} {C : ℝ} (ht : Data.Tail o C) (h0 : o.a = 0) (c x : ℝ) :
    ∃ v : Velocity, v.unit ∧ ¬ moving o c x v := by
  let a := Particle.mark o c 0 0
  let f := fun r : ℝ => endpoint o a ![x,r] 1
  have hc := continuous_limit (o := o) ht le_rfl (c-2*o.h o.a) (fun m p => by
    simpa using arrival ht h0 m p)
  have aux (g : Liouville.Launch → Plane) (hg : Continuous g) :
      Continuous (fun r : ℝ => g ((0:Plane),![x,r]) 1) := by
    have hv : Continuous (fun r : ℝ => ((0:Plane),(![x,r] : Plane))) := by
      refine continuous_const.prodMk (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const (y := x)
      exact continuous_id
    have hw : Continuous (fun z : Plane => z 1) := continuous_apply 1
    exact hw.comp (hg.comp hv)
  have hf : Continuous f := by
    have hw := aux _ hc
    unfold limitMap at hw
    exact hw
  let d := |Liouville.drift o a 0|
  have hd : ∀ r, |r-f r| ≤ d := fun r => by
    have hh := (arrival ht h0 a ![x,r]).rho _ le_rfl
    rw [path_zero] at hh
    exact hh.trans (le_abs_self _)
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (f := f) (neg_le_self (abs_nonneg (Liouville.drift o a 0)))
    hf.continuousOn (show (0:ℝ) ∈ Icc (f (-d)) (f d) from
      ⟨by linarith only [(abs_le.mp (hd (-d))).1],by linarith only [(abs_le.mp (hd d)).2]⟩)
  refine ⟨frameAt o a 0 x r,Particle.unit h0.le _ _ _,?_⟩
  change ¬ moving o c (![x,r] 0) (frameAt o a 0 (![x,r] 0) (![x,r] 1))
  rw [moving_of h0 c 0 0 ![x,r]]
  exact fun h => h.elim (fun e => e rfl) (fun hh => hh.elim (fun e => e rfl) (fun e => e hr))

variable {A C x c : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

def SlowArea (g : Weaver.Metric) (b : Logbook A C x) :=
  ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
    let M := f.weyl g τ
    Quiet M (b.area i) (b.a.o.φ (b.parameter τ)) (K*log (b.area i)) ∧
    3*b.area i < log (Cost.clearance M)

theorem Actual.slowArea (p : Actual g b) (h : ¬moving b.a.o c (b.θ 0) b.start) :
    SlowArea g b := by
  obtain ⟨K,hK,hk⟩ := b.quiet_band h
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,b.area_top.eventually (Selection.log_dominated 1 K)]
    with i hi ht f τ hτ
  have hm := (b.between hτ).1
  have hu := b.dated hm
  have hv := b.geodesic.unit _ hu
  have hw := Gauge.rotation (f.ortho _ hu) hv (f.time _ hu)
  have he : Precision.radius (f.weyl g τ) = Precision.radius (b.tide (b.parameter τ)) := by
    rw [Axes.weyl,← f.at_age g hu,(p.read_noise f hu).exactRadius]
  have hd : Cost.clearance (f.weyl g τ) = Cost.clearance (b.tide (b.parameter τ)) := by
    rw [Cost.clearance,he,Cost.clearance,Optics.weight,Axes.weyl,Axes.matrix,
      Gauge.rest_change _ _ (f.ortho _ hu) hv,Gauge.unmapped,Gauge.power_eq hw,p.measurement _ hu]
    rfl
  have ha := active (b.within_arc hm)
  have hh := (sqrt_le_iff.mp ((phi_le ha).trans (Duration.third b.track.tail ha))).2
  have hf := log_neg (b.a.o.φpos ha) (hh.trans_lt (by norm_num))
  dsimp only [Quiet]
  rw [he,hd]
  rw [pow_one] at ht
  exact ⟨hi _ hm,by linarith only [ht,hf,(abs_le.mp (hi _ hm).2.2.2).1]⟩

theorem SlowArea.digits (h : SlowArea g b)
    {S : Set ℝ} (hr : Watch.Regular S) (hx : x ∈ S) (f : Axes b) {τ : ℕ → ℝ}
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) :
    Tendsto (fun i => Precision.digits (f.weyl g (τ i))/i) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := h
  have ha : Tendsto (fun i => log (b.area i)/i) atTop (𝓝 Entropy.h) := by
    apply Tilt.level_rate (b := b) hr hx one_pos
    filter_upwards [b.area_top.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)] with i hi hi'
    rw [Duration.Range,one_mul]
    exact ⟨by linarith only [hi],le_mul_of_one_le_right hi.le (one_le_pow₀ hi')⟩
  have hc : Tendsto (fun i => log (K*log (b.area i))/i) atTop (𝓝 0) := by
    have hj := (tendsto_log_atTop.comp b.area_top).const_mul_atTop hK
    have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hj).mul (ha.const_mul K)
    rw [zero_mul] at hl
    apply hl.congr'
    filter_upwards [(tendsto_log_atTop.comp b.area_top).eventually (eventually_gt_atTop 0)] with i hi
    change 0 < log (b.area i) at hi
    change log (K*log (b.area i))/(K*log (b.area i)) * (K*(log (b.area i)/i)) = _
    rw [← mul_div_assoc,div_mul_div_cancel₀ (by positivity)]
  have hl : Tendsto (fun i : ℕ => log (-log (3/4))/(i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : ∀ᶠ i in atTop, Precision.digits (f.weyl g (τ i)) ∈
      Icc (log (-log (3/4))) (log (K*log (b.area i))) := by
    filter_upwards [hk,ht] with i hi hτ
    obtain ⟨hr₀,h₁,hd,_⟩ := (hi f _ hτ).1
    have hh : 0 < weight (f.weyl g (τ i)) :=
      hd.trans_le (Cost.clearance_le _)
    have hr₁ := le_of_mul_le_mul_right (Guard.clearance_bound (f.weyl g (τ i))) hh
    have ha' := neg_pos.mpr (log_neg (by norm_num : (0:ℝ) < 3/4) (by norm_num))
    have hb := neg_le_neg (log_le_log hr₀ hr₁)
    rw [Precision.digits,one_div,log_inv]
    exact ⟨log_le_log ha' hb,log_le_log (ha'.trans_le hb) ((neg_le_abs _).trans h₁)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hc
    (ht'.mono fun i hi => div_le_div_of_nonneg_right hi.1 (Nat.cast_nonneg _))
    (ht'.mono fun i hi => div_le_div_of_nonneg_right hi.2 (Nat.cast_nonneg _))

structure Exceptional (g : Weaver.Metric) (b : Logbook A C x) : Prop extends Actual g b where
  slow : ¬moving b.a.o 0 (b.θ 0) b.start
  area : SlowArea g b
  digits : ∀ (f : Axes b) (τ : ℕ → ℝ), (∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) →
    Tendsto (fun i => Precision.digits (f.weyl g (τ i))/i) atTop (𝓝 0)

end
end Tidal.Letter
