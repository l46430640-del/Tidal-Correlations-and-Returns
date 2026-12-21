import Tidal.Tube.Border

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The test is discontinuous. Outside a summable sequence of strips
about its two edges it nevertheless has exactly the ideal outcome.
All choices of observers may be made after this exceptional set is removed. -/

def radius (i : ℕ) := exp (-Watch.decimal i)

theorem radius_le (i : ℕ) : radius i ≤ 1 := by
  rw [radius,Watch.decimal_radius]
  exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))

theorem radius_sum : Summable radius := by
  unfold radius
  simp_rw [Watch.decimal_radius,one_div,← inv_pow]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

variable {x y δ t p e A C A' C' : ℝ}

theorem faithful (hx : x ∈ J) (hy : y ∈ J) (ht : t ≤ 1) (he : 1 < e)
    (hd : δ ≤ 1) (hp : |p-P x| ≤ δ) (he' : |e-E y| ≤ δ)
    (h : (x,y) ∉ border t (32*δ)) :
    |residual p e| ≤ t ↔ |F x y| ≤ t := by
  have hh : 1 ≤ P x := by linarith [P_ge hx]
  have hh' : 1 ≤ p := by linarith [P_ge hx,(abs_le.mp hp).1]
  have outside : 32*δ < abs (|F x y|-t) := by
    by_contra! hn
    exact h (edge_mem hx hy hn)
  constructor
  · intro hm
    have ha : |residual p e-F x y| ≤ 32*δ :=
      sensitivity hh' he (hm.trans ht) hh (E_gt hy) hd hp he'
    by_contra! hn
    rw [abs_of_pos (sub_pos.mpr hn)] at outside
    linarith only [ha,hm,outside,abs_sub_abs_le_abs_sub (F x y) (residual p e),
      abs_sub_comm (F x y) (residual p e)]
  intro hm
  rw [abs_sub_comm] at hp he'
  have ha : |F x y-residual p e| ≤ 32*δ :=
    sensitivity hh (E_gt hy) (hm.trans ht) hh' he hd hp he'
  rw [abs_of_nonpos (sub_nonpos.mpr hm)] at outside
  linarith only [ha,outside,abs_sub_abs_le_abs_sub (residual p e) (F x y),
    abs_sub_comm (F x y) (residual p e)]

open Letter

def clear (w : ℕ → ℝ) (q : Pair) :=
  ∀ᶠ i in atTop, moves i i q ∉ border (w i) (32*radius i)

theorem clear_ae (w : ℕ → ℝ) : ∀ᵐ q ∂area, clear w q :=
  avoided (fun i => by unfold radius; positivity) (radius_sum.mul_left 32) w

theorem agreement {w : ℕ → ℝ} (hw : ∀ i, w i ∈ I) (hq : clear w (x,y))
    (b : Logbook A C x) (c : Logbook A' C' y) :
    ∀ᶠ i in atTop, |residuals b c i| ≤ w i ↔ moves i i (x,y) ∈ window (w i) := by
  filter_upwards [hq,b.early_error,c.late_error] with i h hi hj
  have hx := (b.chain.point.iter i).1
  have hy := (c.chain.point.iter i).1
  have he : |b.P i-P (gaussMap^[i] x)| ≤ radius i := by
    rw [P,sub_neg_eq_add]
    exact hi.trans (div_le_self (exp_pos _).le (by norm_num))
  have ht := hj.trans (div_le_self (exp_pos _).le (by norm_num))
  exact (faithful hx hy (hw i).2 (c.E_gt i) (radius_le i) he ht h).trans
    ⟨fun hh => ⟨hx,hy,hh⟩,fun hh => hh.2.2⟩

end
end Tidal.Tube
