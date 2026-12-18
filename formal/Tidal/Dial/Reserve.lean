import Tidal.Dial.Cone

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open Cost BianchiIX

variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}

def level (N : Mat) := log (distance N)/2

namespace Actual
open Tilt
variable (p : Actual g b)
include p

theorem protection :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ N : Mat, let M := f.weyl g τ
        let E := Optics.weight (M-N)
        E ≤ exp (2*b.area i-K*log (b.area i)) →
        (clearance M/2 ≤ clearance N ∧ clearance N ≤ 2*clearance M) ∧
          special N ≠ 0 ∧ |Dial.q N-1-gaussMap^[i] x| ≤ b.sharp i K*(1+E) := by
  obtain ⟨J,hJ,h⟩ := p.safe_band
  obtain ⟨L,hL,l⟩ := p.clearance_bound
  obtain ⟨K,hK,k⟩ := p.stable_reading
  let R := J+L+K+log 10
  have hp := log_pos (by norm_num : (1:ℝ)<10)
  refine ⟨10*R,by unfold R; positivity,?_⟩
  filter_upwards [h,l,k,(tendsto_log_atTop.comp b.area_top).eventually
    (eventually_ge_atTop 1)] with i hi hl hk ht f τ hτ N M E hN
  change 1 ≤ log (b.area i) at ht
  let H := R*log (b.area i)
  have hu : log 10 ≤ H ∧ J*log (b.area i) ≤ H ∧ L*log (b.area i) ≤ 2*H ∧
      K*log (b.area i) ≤ H := by
    unfold H R
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [le_mul_of_one_le_right hp.le ht,hp,
      mul_pos hJ (one_pos.trans_le ht),mul_pos hL (one_pos.trans_le ht),mul_pos hK (one_pos.trans_le ht)]
  obtain ⟨h₁,h₂,h₃⟩ := hi f τ hτ
  have h₄ : Guard.Protects M := by simpa only [one_smul] using h₃ 1 one_ne_zero
  have hd : exp (2*b.area i-2*H) ≤ clearance M := (exp_le_exp.mpr
    (sub_le_sub_left hu.2.2.1 _)).trans (hl f τ hτ).le
  rw [mul_assoc] at hN
  obtain ⟨he,hs,hu'⟩ := response h₄ h₁ hd hu.1 hN
  have h₀ := abs_le.mp ((lipschitz M N).trans he)
  have hx : special N ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hs)
  refine ⟨⟨by linarith only [h₀.2],by linarith only [h₀.1,(exp_pos _).trans_le hd]⟩,hx,?_⟩
  rw [same_shape N hx,Logbook.sharp,mul_assoc]
  apply convert_error (hp.le.trans hu.1) (h₂.trans (exp_le_exp.mpr hu.2.1)) hu'
  exact (hk f τ hτ _ hs).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr hu.2.2.2) (by positivity))

variable {L τ m : ℕ → ℝ} {N : ℕ → Mat}

theorem level_range (f : Axes b)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ exp (L i))
    (hb : b.Within L) :
    ∃ K > 0, ∀ᶠ i in atTop, Duration.Range K (b.area i) (level (N i)) := by
  obtain ⟨J,hj,h⟩ := p.clearance_bound
  obtain ⟨K,hk,k⟩ := p.protection
  obtain ⟨D,hd,d⟩ := p.sample_clock 0 one_pos
  refine ⟨Cutoff.coefficient C+1,add_pos (Cutoff.coefficient_pos C) one_pos,?_⟩
  filter_upwards [h,k,d,ht,hn,hb K hk,hb D hd,b.area_top.eventually (Selection.log_dominated 1 J),
    b.area_top.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop 1)]
    with i hi hh hi' ht' hn' hu hv h₀ h₁ h₂
  change 1 ≤ log (b.area i) at h₂
  have he := (hh f _ ht' _ (hn'.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr hu)))).1
  have hq := (hi' f _ ht' _ (hn'.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr hv)))).1.1.range.1
  rw [pow_one] at h₀
  have ha : exp (b.area i)/2 ≤ clearance (N i) := by
    apply le_trans _ he.1
    exact div_le_div_of_nonneg_right ((exp_le_exp.mpr
      (by linarith only [h₀])).trans (hi f _ ht').le) two_pos.le
  have hl := log_le_log (by positivity) ha
  have ha' := le_trans he.2 (mul_le_mul_of_nonneg_left (p.clearance_ceiling f ht') two_pos.le)
  have hr := log_le_log ((by positivity : 0 < exp (b.area i)/2).trans_le ha) ha'
  rw [log_div (by positivity) (by positivity),log_exp] at hl
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp] at hr
  push_cast at hr
  have h₃ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₄ := le_mul_of_one_le_right ((by norm_num : (0:ℝ)≤2).trans h₁) (one_le_pow₀ h₂ (n := 3))
  rw [level,distance_eq _ hq]
  exact ⟨by linarith only [hl,h₁,h₃],by linarith only [hr,h₃,h₁,h₄]⟩

end Actual

end
end Tidal.Letter
