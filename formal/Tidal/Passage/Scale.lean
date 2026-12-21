import Tidal.Passage.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}
open Rigidity

def localRatio (o : Orbit) (t : ℝ) := o.h t/√(o.e t)

namespace Site
variable (h : Site a i t)
include h

theorem wave : 0 < a.o.e t := Surge.positive h.active
theorem unit : 0 < √(a.o.e t) := sqrt_pos.mpr h.wave
theorem wave_le : √(a.o.e t) ≤ a.o.h t := sqrt_le_iff.mpr
  ⟨(a.o.hpos h.active).le,(a.o.e_lt h.active).le⟩
theorem p_le : |a.o.p t| ≤ √(a.o.e t) := le_of_sq_le_sq (by
  rw [sq_abs,sq_sqrt h.wave.le,Orbit.e]; exact le_add_of_nonneg_right (sq_nonneg _)) h.unit.le
theorem sq_wall : Rigidity.wall a.o t^2 ≤ err a i*a.o.e t := by
  have hl := (abs_nonneg _).trans h.wall.1
  have he := pow_le_pow_left₀ hl h.wall.2 2
  rwa [mul_pow,sq_sqrt h.wave.le,mul_comm (a.o.e t)] at he
theorem sq_j : a.o.j t^2 ≤ err a i*a.o.e t := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h.wall.1 2).trans h.sq_wall
theorem jw : |Rigidity.wall a.o t*a.o.j t| ≤ err a i*a.o.e t := by
  have hl := (abs_nonneg _).trans h.wall.1
  rw [abs_mul,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left h.wall.1 hl).trans (by rw [← sq]; exact h.sq_wall)
theorem missing : √(a.o.e t)-|a.o.p t| ≤ err a i*√(a.o.e t) := by
  apply le_of_mul_le_mul_right _ h.unit
  have he : a.o.e t = a.o.p t^2+a.o.j t^2 := rfl
  have hp := mul_le_mul_of_nonneg_right h.p_le (abs_nonneg (a.o.p t))
  rw [← sq,sq_abs] at hp
  rw [sub_mul,← sq,sq_sqrt h.wave.le,mul_assoc,← sq,sq_sqrt h.wave.le]
  linarith only [hp,he,h.sq_j]

theorem close : |a.v i / √(a.o.e t)-1| ≤ 2*err a i := by
  have h₁ := h.unit
  have h₂ := err_pos a i
  have hv : a.v i ≤ 2*√(a.o.e t) := by
    linarith only [h.p_le,h.speed,mul_le_mul_of_nonneg_right h.late (a.vpos i).le,a.vpos i]
  rw [div_sub_one h₁.ne',abs_div,abs_of_pos h₁,div_le_iff₀ h₁,abs_le]
  constructor
  · linarith only [h.cap,h.missing,mul_pos h₁ h₂]
  linarith only [h.p_le,h.speed,mul_le_mul_of_nonneg_left hv h₂.le]

theorem factor : |localRatio a.o t/ratio a i-1| ≤ 3*err a i := by
  have hv := a.vpos i
  have hh := hv.trans (a.vlt i)
  have he := h.unit
  have hb : a.v i / √(a.o.e t) ≤ 2 := by linarith only [(abs_le.mp h.close).2,h.late]
  rw [show localRatio a.o t/ratio a i-1 =
    (a.o.h t/a.H i-1)*(a.v i/√(a.o.e t))+(a.v i/√(a.o.e t)-1) by
      unfold localRatio ratio; field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (div_pos hv he)]
  linarith only [h.close,mul_le_mul h.H hb (div_pos hv he).le (half_pos (err_pos a i)).le]

theorem size_ratio : |localRatio a.o t-ratio a i| ≤ 3*err a i*ratio a i := by
  have hr := zero_lt_one.trans (one a i)
  have hf := h.factor
  rwa [div_sub_one hr.ne',abs_div,abs_of_pos hr,div_le_iff₀ hr] at hf

theorem bracket : ratio a i/2 ≤ localRatio a.o t ∧ localRatio a.o t ≤ 2*ratio a i := by
  have hr := zero_lt_one.trans (one a i)
  obtain ⟨hl,hu⟩ := abs_le.mp h.size_ratio
  constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_right h.late hr.le,hr]

theorem ge : 1 ≤ localRatio a.o t := (one_le_div h.unit).mpr h.wave_le

end Site

end
end Tidal.Passage
