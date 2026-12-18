import Tidal.Tube.Readings

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Multiplying either height by its phase makes a decreasing
function. This single order fact controls fractional errors, down
to arbitrarily small phases and arbitrarily large readings. -/

variable {x y : ℝ}

theorem P_factor (hx : 0 < x) :
    x*P x = 27/4*(1+1/((1+x)^2-1))^2/(2+x) := by
  have h := sub_pos.mpr (one_lt_pow₀ (show 1 < 1+x by linarith) (by decide : 2 ≠ 0))
  unfold P hit
  field_simp
  ring

theorem E_factor (hx : 0 < x) :
    x*E x = 27/4*(1+1/((1+x)^2-1))*(1/((1+x)^2-1))/(2+x) := by
  have h := sub_pos.mpr (one_lt_pow₀ (show 1 < 1+x by linarith) (by decide : 2 ≠ 0))
  unfold E era
  field_simp
  ring

theorem products :
    AntitoneOn (fun x => x*P x) (Ioi (0:ℝ)) ∧ AntitoneOn (fun x => x*E x) (Ioi (0:ℝ)) := by
  suffices ∀ {x y}, 0 < x → 0 < y → x ≤ y → y*P y ≤ x*P x ∧ y*E y ≤ x*E x from
    ⟨fun _ hx _ hy h => (this hx hy h).1,fun _ hx _ hy h => (this hx hy h).2⟩
  intro x y hx hy hxy
  have ha := sub_pos.mpr (one_lt_pow₀ (show 1 < 1+x by linarith) (by decide : 2 ≠ 0))
  have hb := sub_pos.mpr (one_lt_pow₀ (show 1 < 1+y by linarith) (by decide : 2 ≠ 0))
  constructor
  · simp only [P_factor hx,P_factor hy]
    gcongr
  simp only [E_factor hx,E_factor hy]
  gcongr

theorem fractional {H : ℝ → ℝ} (h : AntitoneOn (fun x => x*H x) (Ioi (0:ℝ)))
    (hx : 0 < x) (hy : 0 < y) : |y-x| * H y ≤ x*|H y-H x| := by
  rcases le_total x y with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [h hx hy hl,mul_le_mul_of_nonneg_left (neg_le_abs (H y-H x)) hx.le]
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [h hy hx hl,mul_le_mul_of_nonneg_left (le_abs_self (H y-H x)) hx.le]

end
end Tidal.Tube
