import Tidal.Plateau.Instrument
import Tidal.Advance.Snapshot

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Logbook
variable {F G : ℕ → ℝ} {L M : ℕ → ℝ}

/-- A linear error estimate with a polynomial loss absorbs both
the supplied instrument tolerance and the desired prediction depth. -/
theorem consume {K : ℝ} (hk : 0 < K)
    (hx : Watch.Typical x) (hL : ∀ᶠ i in atTop, 0 ≤ L i)
    (hn : ∀ᶠ i in atTop, G i ≤ exp (L i))
    (hp : Watch.Precision M) (h : b.Within (fun i => M i+L i))
    (hg : ∀ᶠ i in atTop, G i ≤ exp (2*b.area i-K*log (b.area i)) →
      |F i-BianchiIX.gaussMap^[i] x| ≤ b.sharp i K*(1+G i)) : b.Ahead F M := by
  apply b.of_accurate hx hp
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [hg,h K hk,h (K+log 2) (by positivity),hp.top.eventually (eventually_ge_atTop 0),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1),hL,hn]
    with i hi h₀ h₁ h₂ h₃ hl' hn'
  have he := hi (hn'.trans (exp_le_exp.mpr (by linarith only [h₀,h₂])))
  apply he.trans
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : 1 ≤ (3:ℝ)/2))
  refine (mul_le_mul_of_nonneg_left (add_le_add (one_le_exp_iff.mpr hl') hn')
    (exp_pos _).le).trans ?_
  change 1 ≤ log (b.area i) at h₃
  rw [show exp (L i)+exp (L i) = exp (log 2+L i) by
    rw [exp_add,exp_log (show (0:ℝ)<2 by norm_num),two_mul],← exp_add,exp_le_exp]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ hl.le]

end Logbook

namespace Actual
open BianchiIX Tilt
variable {g : Weaver.Metric} (p : Actual g b) {c : ℝ} {a : ℂ}
  {τ L M : ℕ → ℝ} {N : ℕ → Mat}

include p

theorem error_budget (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hL : ∀ᶠ i in atTop, 0 ≤ L i)
    (hn : ∀ᶠ i in atTop, Optics.weight (a • f.weyl g (τ i)-N i) ≤ exp (L i))
    (hp : Watch.Precision M) (h : b.Within (fun i => M i+L i)) :
    b.Ahead (Tilt.phase ∘ N) M := by
  obtain ⟨K,hk,k⟩ := p.instrument_error hm ha
  refine Logbook.consume hk hx hL hn hp h ?_
  filter_upwards [k,ht] with i hi ht' using fun h' => (hi f _ ht' _ h').2

end Actual

namespace Tilt
open Cost Optics
open scoped Matrix.Norms.Frobenius

/-- This precision test involves only the supplied report N and the
quoted absolute error exp L. -/
def readable (N : ℕ → Mat) (L M : ℕ → ℝ) :=
  ∀ K > 0, ∀ᶠ i in atTop,
    M i+L i+K*log (max 2 (area (N i))) ≤ 2*area (N i)

theorem transfer {T Z H L : ℝ} {W N : Mat} (hc : Resolves W T Z H)
    (hl : 0 ≤ L) (hn : weight (W-N) ≤ exp L) (h : log 3+L ≤ 2*area N) :
    Resolves N T Z (H-2*log (1-1/2)) := by
  have hp : 0 < clearance N := by
    refine (clearance_nonneg _).lt_of_ne fun he => ?_
    rw [area,← he,log_zero] at h
    linarith only [h,hl,log_pos (show (1:ℝ)<3 by norm_num)]
  have hd : 3*exp L ≤ clearance N := by
    rw [area,mul_div_cancel₀ _ two_ne_zero] at h
    rw [← exp_log hp,← exp_log (show (0:ℝ)<3 by norm_num),← exp_add]
    exact exp_le_exp.mpr h
  apply hc.noise (show (1/2:ℝ) ∈ Ico 0 1 by norm_num)
  have ht := (abs_le.mp ((lipschitz W N).trans hn)).1
  rw [Tidal.Precision.frobenius,norm_sub_rev,← Tidal.Precision.frobenius]
  linarith only [hd,ht,hn]

end Tilt

namespace Actual
open Tilt Cost
variable {g : Weaver.Metric} (p : Actual g b) {c : ℝ} {a : ℂ}
  {τ L M : ℕ → ℝ} {N : ℕ → Mat}

include p

theorem from_report (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hL : ∀ᶠ i in atTop, 0 ≤ L i)
    (hn : ∀ᶠ i in atTop, Optics.weight (a • f.weyl g (τ i)-N i) ≤ exp (L i))
    (hp : Watch.Precision M) (hr : readable N L M) :
    b.Ahead (Tilt.phase ∘ N) M := by
  obtain ⟨K,hK,h⟩ := p.band_area hm
  let R := K+|log ‖a‖|+|2*log (1-1/2)|
  have hR : 0 < R := by unfold R; positivity
  refine p.error_budget f hx hm ha ht hL hn hp ?_
  intro D hD
  filter_upwards [h,ht,hL,hn,hr (2*(D+2*R)) (by positivity),
    hp.top.eventually (eventually_ge_atTop (log 3)),b.area_top.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1),
    b.area_top.eventually (Selection.log_dominated 1 (2*R))]
    with i hi ht' hl h₀ h₁ h₂ h₃ h₄ h₅
  set Y := Cost.area (N i)
  have hd : 0 ≤ log (max 2 Y) :=
    log_nonneg (le_trans (by norm_num : (1:ℝ)≤2) (le_max_left ..))
  have h₆ := Tilt.transfer ((hi f _ ht').2.scale ha) hl h₀ (by
    linarith only [h₁,h₂,mul_nonneg (show 0 ≤ 2*(D+2*R) by positivity) hd])
  have hy : |Y-b.area i| ≤ R*log (b.area i) := by
    refine h₆.clock.trans ?_
    change 1 ≤ log (b.area i) at h₄
    unfold R
    linarith only [mul_le_mul_of_nonneg_left h₄ (abs_nonneg (log ‖a‖)),
      mul_le_mul_of_nonneg_left h₄ (abs_nonneg (2*log (1-1/2))),neg_le_abs (2*log (1-1/2))]
  rw [pow_one] at h₅
  have ht'' : log (b.area i)/2 ≤ log (max 2 Y) :=
    (Snapshot.compare h₃ (hy.trans (by linarith only [h₅]))).1.trans
      (log_le_log (by linarith only [h₃,h₅,(abs_le.mp hy).1]) (le_max_right ..))
  linarith only [(abs_le.mp hy).2,h₁,mul_le_mul_of_nonneg_left ht'' (show 0 ≤ D+2*R by positivity)]

/-- The report itself supplies the phase and the forecast length.
The sampling times need not be either of the two crossings. -/
theorem interval_snapshot (n : ℕ) (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    {k : ℝ} (hn : ∀ᶠ i in atTop, Optics.weight (a • f.weyl g (τ i)-N i) ≤
      exp (k*log (b.area i)^(n+1))) :
    b.Range (Tilt.phase ∘ N) (Snapshot.nats n ∘ N) := by
  obtain ⟨K,hK,h⟩ := p.instrument_error hm ha
  let L i := |k| * log (b.area i)^(n+1)
  have hlog := (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)
  have hl : ∀ᶠ i in atTop, 0 ≤ L i ∧ Optics.weight (a • f.weyl g (τ i)-N i) ≤ exp (L i) := by
    filter_upwards [hn,hlog] with i hi ht'
    have hp : 0 ≤ log (b.area i) := zero_le_one.trans ht'
    refine ⟨by unfold L; positivity,hi.trans (exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hY : ∀ᶠ i in atTop, |Cost.area (N i)-b.area i| ≤ K*log (b.area i) := by
    filter_upwards [h,hl,ht,hlog,b.area_top.eventually (Selection.log_dominated (n+1) (K+|k|))]
      with i hi he ht' hh hd
    change 1 ≤ log (b.area i) at hh
    have hu := pow_le_pow_right₀ hh (show 1 ≤ n+1 by omega)
    rw [pow_one] at hu
    have hm' : L i ≤ 2*b.area i-K*log (b.area i) := by
      unfold L
      linarith only [hd,mul_le_mul_of_nonneg_left hu hK.le,
        mul_pos (by positivity : 0 < K+|k|) (zero_lt_one.trans_le (one_le_pow₀ hh (n := n+1)))]
    exact (hi f _ ht' _ (he.2.trans (exp_le_exp.mpr hm'))).1.clock
  have hp := b.automatic (Y := Cost.area ∘ N) n hK hY
  refine Logbook.range hp (p.error_budget f hx hm ha ht (hl.mono fun _ h => h.1)
    (hl.mono fun _ h => h.2) (b.full_precision hp) ?_)
  intro D hD
  filter_upwards [hY,hlog,b.area_top.eventually (Snapshot.reserve n hK (D+|k|))] with i hy hh hd
  have hu := pow_le_pow_right₀ hh (show 1 ≤ n+1 by omega)
  rw [pow_one] at hu
  change Snapshot.budget n (Cost.area (N i))+|k| * log (b.area i)^(n+1)+
    D*log (b.area i) ≤ 2*b.area i
  change log (b.area i) ≤ log (b.area i)^(n+1) at hu
  linarith only [(hd _ hy).1,mul_le_mul_of_nonneg_left hu hD.le]

theorem any_instant (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    {B : ℝ} (hn : ∀ᶠ i in atTop, Optics.weight (a • f.weyl g (τ i)-N i) ≤ B) :
    b.Range (Tilt.phase ∘ N) (Snapshot.nats 0 ∘ N) := by
  refine p.interval_snapshot 0 f hx hm ha ht (k := 1) ?_
  filter_upwards [hn,b.area_top.eventually (eventually_ge_atTop B),
    b.area_top.eventually (eventually_gt_atTop 0)] with i hi he hp
  rw [one_mul,pow_one,exp_log hp]
  exact hi.trans he

end Actual

end
end Tidal.Letter
