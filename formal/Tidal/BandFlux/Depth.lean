import Tidal.BandFlux.Contrast

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def radius (m b : ℕ) := 8*width m / (width b*log 2)^2

theorem positive (m b : ℕ) : 0 < radius m b := by
  unfold radius
  have := width_pos m
  have := width_pos b
  have := log_pos (by norm_num : (1:ℝ)<2)
  positivity

theorem series (m : ℕ) : Summable (radius m) := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply (h.mul_left (8*width m/log 2^2)).congr
  intro b
  simp only [radius,width,Nat.cast_add,Nat.cast_one,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem cost_band {b m : ℕ} (hb : 1 ≤ b) (ht : T ∈ Ico ((2:ℝ)^b) (2*2^b)) :
    width m * Xi T ≤ 2^b*radius m b := by
  have hn := log_pos (by norm_num : (1:ℝ)<2)
  have hp := log_le_log (by positivity) ht.1
  rw [log_pow] at hp
  have he : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hw : width b*log 2 ≤ 2*log T := by
    unfold width
    nlinarith
  have hl : 0 < log T := by nlinarith
  have hh := width_pos b
  have hy := width_pos m
  rw [Xi,radius,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul ht.2.le (pow_le_pow_left₀ (by positivity) hw 2) (sq_nonneg _) (by positivity))
    hy.le]

theorem deep (A : ℝ) : ∀ᵐ v ∂volume, 0 < v 2 → Deep (Generic.initial A v) := by
  filter_upwards [exhaust A,ae_all_iff.mpr fun c : ℕ => ae_all_iff.mpr fun m : ℕ =>
    summable_contrast A (width_pos c) (positive m) (series m)] with v hv hs hn M
  obtain ⟨c,hc⟩ := eventually_atTop.1 (hv hn)
  have hv' : v ∈ layer A (width c) := by simpa [width] using hc (c+1) (by omega)
  obtain ⟨m,hm⟩ := exists_nat_gt M
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hs c m)
  have hh := Selection.diverge hv'.2.2.1
  filter_upwards [hh.eventually (eventually_ge_atTop ((2:ℝ)^(k+1))),
    hh.eventually (eventually_gt_atTop (2*width c)),eventually_gt_atTop (0:ℝ)] with t ht hu ht' hz
  let x := flow t (Generic.initial A v)
  change (2:ℝ)^(k+1) ≤ x 0 at ht
  change 2*width c < x 0 at hu
  have hx : 1 ≤ x 0 := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht
  obtain ⟨b,hb,hb'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  have hlt := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).lt_iff_lt.mp (ht.trans_lt hb')
  rw [pow_succ,mul_comm] at hb'
  have hT : x 0 ∈ Ico ((2:ℝ)^b) (2*2^b) := ⟨hb,hb'⟩
  have hp : x 2 ≠ 0 := nonzero hv' (t := t) (B := Set.univ) ⟨ht',hT,hz,mem_univ _⟩
  have hw := width_pos c
  have hf : Turn.State.h x ≤ width c/x 0 := (hv'.2.2.2 t ht'.le (by linarith)).1
  have hh' : Turn.State.h x ≤ 1/2 :=
    hf.trans ((div_le_iff₀ (by linarith : 0 < x 0)).mpr (by linarith))
  have hq : 2^b*radius m b < |contrast x| := lt_of_not_ge fun h =>
    hk b (by omega) ⟨hn,t,ht',hT,hz,hp,
      hf.trans (div_le_div_of_nonneg_left hw.le (by positivity) hb),h⟩
  have hi : M*Xi (x 0) ≤ |contrast x| :=
    (mul_le_mul_of_nonneg_right (show M ≤ width m by unfold width; linarith)
      (show 0 ≤ Xi (x 0) from div_nonneg (by linarith) (sq_nonneg _))).trans
        ((cost_band (by omega) hT).trans hq.le)
  exact ⟨hi.trans (narrow hz hh'),hi⟩

end
end Tidal.BandFlux
