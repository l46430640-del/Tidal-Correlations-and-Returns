import Tidal.Optical.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {a : Mark} {r x ρ : ℝ}

def mismatch (a : Mark) := a.k-a.c*a.m

def massCoefficient (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :=
  o.R t*(back o t).F (p t 0)+(a.m*(back o t).F (p t 0))^2+
    (back o t).L a (p t 0)^2

theorem height_zero (o : Orbit) (p : ℝ → Plane) :
    Tendsto (fun t => (back o t).F (p t 0)) atTop (𝓝 0) := by
  have ht := (vanishes_R o).add (o.h_zero.const_mul 2)
  rw [mul_zero,zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop o.a).mono fun _ h => (F_pos _ (back_good h)).le)
    ((eventually_ge_atTop o.a).mono fun _ h => F_le h _)

theorem offset_limit (o : Orbit) (a : Mark) (p : ℝ → Plane) :
    Tendsto (fun t => (back o t).L a (p t 0)) atTop (𝓝 (mismatch a)) := by
  have hp : Tendsto (fun t => o.p t*cos (p t 0)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ o.h_zero
    filter_upwards [eventually_ge_atTop o.a] with t ht
    rw [Function.comp_apply,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (o.p_lt ht).le
  have hq := (((o.h_zero.const_mul 2).const_add a.c).sub hp).mul_const a.m
  rw [mul_zero,add_zero,sub_zero] at hq
  exact hq.const_sub a.k

theorem mass_coefficient (o : Orbit) (a : Mark) (p : ℝ → Plane) :
    Tendsto (massCoefficient o a p) atTop (𝓝 (mismatch a^2)) := by
  have hf := height_zero o p
  have hh := (((vanishes_R o).mul hf).add ((hf.const_mul a.m).pow 2)).add
    ((offset_limit o a p).pow 2)
  rw [mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,zero_add] at hh
  exact hh

theorem energy_limit (o : Orbit) (a : Mark)
    (hr : Tendsto (fun t => p t 1) atTop (𝓝 r)) :
    Tendsto (packet o a p) atTop (𝓝 |r|) := by
  have he := ((hr.pow 2).add ((limits o).2.2.2.mul (mass_coefficient o a p))).sqrt
  rw [zero_mul,add_zero,sqrt_sq_eq_abs] at he
  exact he

/-- Exact rescaled projections, also valid at the poles. -/
theorem scaled (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    let u := frameAt o a t x ρ
    let W := (back o t).W a x ρ
    u.x / u.G / √(o.φ t) = a.m*(back o t).F x/W ∧
    u.y / u.G / √(o.φ t) = (back o t).L a x/W ∧
    (1/u.G)/√(o.φ t) = o.R t*root (o.s t) x/W := by
  have hu := root_pos (o.s t) x
  have hb := sqrt_pos.mpr (o.φpos ht)
  have hr := o.rpos ht
  simp only [frameAt,U,V,base,Sky.F,back,← root_sq]
  split_ands <;> field_simp

theorem deficit (ht : o.a ≤ t) (a : Mark) (p : ℝ → Plane) :
    let u := velocity o a p t
    let W := packet o a p t
    (1-|u.b/u.G|)/o.φ t = massCoefficient o a p t / (W*(W+|p t 1|)) := by
  have hs := back_good ht
  have hw := W_pos a (p t 0) (p t 1) hs
  have hf := o.φpos ht
  let W := packet o a p t
  have hc : W^2 = (p t 1)^2+o.φ t*massCoefficient o a p t := W_sq a _ _ hs
  have hp : 0 < W := hw
  have he : 0 < W+|p t 1| := by positivity
  dsimp only [velocity]
  rw [← angular_eq ht,abs_div,abs_of_pos hw]
  change (1-|p t 1|/W)/_ = _/(W*(W+_))
  field_simp
  nlinarith only [hc,sq_abs (p t 1)]

end
end Tidal.Optical
