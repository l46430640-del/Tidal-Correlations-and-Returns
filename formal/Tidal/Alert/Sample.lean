import Tidal.Alert.Stop
import Tidal.Sensor.Images

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

variable {d η B A C x b M p : ℝ} {e : Logbook A C x} {g : Weaver.Metric}

def Site (d : ℝ) (g : Weaver.Metric) (e : Logbook A C x) :=
  Clear d e ∧ Actual g e

def Sample (η B : ℝ) (g : Weaver.Metric) (e : Logbook A C x) (a : ℕ) (M p : ℝ) :=
  ∃ N, Weighted η B e g a N ∧ |p-(Dial.q N-1)| ≤ exp (-M)/4

def Series (η B b : ℝ) (g : Weaver.Metric) (e : Logbook A C x) (L : ℕ) (p : ℕ → ℝ) :=
  ∀ a ≥ L, Sample η B g e a (power b a) (p a)

theorem available (η B b : ℝ) (g : Weaver.Metric) (e : Logbook A C x) (L : ℕ) :
    ∃ p, Series η B b g e L p :=
  ⟨fun a => Dial.q ((Axes.standard e).weyl g (e.beat a))-1,fun a _ =>
    ⟨_,Weighted.exact η B g (Axes.standard e) (e.stamp_in .late a),
      by simp only [Logbook.stamp,sub_self,abs_zero]; positivity⟩⟩

theorem calibration (A C B : ℝ) (hd : 0 < d) (hη : 0 < η) (hb : 0 < b) (hh : b < h)
    {S : Set ℝ} (hr : Watch.Regular S) :
    ∀ᶠ a : ℕ in atTop, ∀ {x}, x ∈ S → ∀ {e : Logbook A C x} {g}, Site d g e →
      ∀ M ≤ power b a, ∀ p, Sample η B g e a M p → |p-gaussMap^[a] x| ≤ exp (-M)/2 := by
  obtain ⟨v,hv,h₀⟩ := exists_between hh
  obtain ⟨c,hc,L,hL⟩ := accuracy A C hd hη B hr h₀
  have hz := (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hv))).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop L,hz.eventually (eventually_ge_atTop (1+log 4))]
    with a ha he x hx e g hs M hM p hp
  obtain ⟨N,hN,hp⟩ := hp
  have ht := hL hx hs.1 hs.2 a ha N hN
  have hu : M+log 4 ≤ c*exp (v*a) := by
    have hq := mul_le_mul_of_nonneg_right he (exp_pos (b*a)).le
    simp only [Function.comp_apply,sub_mul,mul_assoc,← exp_add,sub_add_cancel] at hq
    have hb' := one_le_exp_iff.mpr (mul_nonneg hb.le (Nat.cast_nonneg a))
    unfold power at hM
    linarith only [hM,hq,le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hb']
  have hw : exp (-(c*exp (v*a))) ≤ exp (-M)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),← exp_log (by norm_num : (0:ℝ)<4),← exp_add,exp_le_exp]
    linarith only [hu]
  linarith only [hw,ht,hp,abs_sub_le p (Dial.q N-1) (gaussMap^[a] x)]

end
end Tidal.Alert
