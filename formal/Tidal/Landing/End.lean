import Tidal.Landing.Limits
import Tidal.Pulse.Carry

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}

theorem OnLeg.height {t : ℝ} (h : OnLeg a κ i t) :
    a.H (i+1) ≤ a.o.h t ∧
    a.o.h t ≤ a.H (i+1) + (a.v (i+1) - inward a i t)/2 := by
  have he := (carry h.mem).2.1
  rw [flowG,flowG,(orientation a i).2.1] at he
  unfold inward
  change a.o.h t - _ - (a.H i - _) ≤ _ at he
  exact ⟨a.o.h_le h.active h.before,by linarith only [he]⟩

theorem Series.energy (h : Series a j C r) (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (x l)) :
    Tendsto (fun l => a.o.h (x l)/a.v (j l)) atTop
      (𝓝 (((1-r)^2+r^2)/(2*r))) := by
  have hu := h.return_energy.add ((h.return_speed.sub (h.momentum hp)).div_const 2)
  rw [sub_self,zero_div,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.return_energy hu ?_ ?_
  · exact hp.mono fun _ hi => div_le_div_of_nonneg_right hi.height.1 (a.vpos _).le
  · filter_upwards [hp] with l hl
    rw [← sub_div,div_right_comm _ _ 2,← add_div]
    exact div_le_div_of_nonneg_right hl.height.2 (a.vpos _).le

theorem Series.decay (h : Series a j C r) (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (x l)) :
    Tendsto (fun l => a.o.φ (x l) / a.o.n (x l)^2) atTop (𝓝 0) := by
  have ht := (((h.energy hp).const_mul 8).div (h.density hp) h.pos.ne').sub_const 4
  have hu := ht.sub ((h.ratio hp).pow 2)
  have hr := h.pos
  rw [show 8*(((1-r)^2+r^2)/(2*r))/r-4-(2/r-2)^2 = 0 by field_simp; ring] at hu
  refine squeeze_zero' (hp.mono fun _ hl => div_nonneg
    (a.o.φpos hl.active).le (sq_nonneg _)) ?_ hu
  filter_upwards [hp] with l hl
  have hv := a.vpos (j l)
  have hn := a.o.npos hl.active
  have he := a.o.constraint hl.active
  unfold Orbit.e at he
  simp only [Pi.div_apply]
  rw [div_pow,sq_abs]
  field_simp
  linarith only [he,sq_nonneg (a.o.j (x l))]

theorem previous (h : a.Late C (3/2)) (hi : 1/2 < a.r i) :
    a.v (i+1)/2 ≤ 2*a.o.n (a.z i) ∧ a.H i ≤ 3*a.H (i+1) := by
  have hw : a.v (i+1) ≤ a.v i := by
    have he := energy_le (a.starts i) (a.chain i).ordered.le
    rw [energy_zero,energy_zero] at he
    exact le_of_sq_le_sq he (a.vpos _).le
  have hl : 0 ≤ remainder a i := (h.bound i).1
  unfold remainder at hl
  exact ⟨by linarith only [root a i,hw,mul_le_mul_of_nonneg_left hi.le (a.vpos i).le],
    by linarith only [hl,a.vlt i,a.vlt (i+1)]⟩

end
end Tidal.Landing
