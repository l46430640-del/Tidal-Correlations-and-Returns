import Tidal.Projection.Triangle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {a b d u : R}

def Between (u : R) := 1/16 < u ∧ u < 16

theorem extremes (ha : 0 < a) (hl : a ≤ b) (hr : b ≤ d) (hg : d < 4*a) :
    Between (a^3/(a*b*d)) ∧ Between (d^3/(a*b*d)) := by
  have hb := ha.trans_le hl
  have hd := hb.trans_le hr
  have he : 0 < a*b*d := by positivity
  have ht : a*b*d ≤ a*d*d := by gcongr
  have hu : a*a*d ≤ a*b*d := by gcongr
  have h₁ := pow_lt_pow_left₀ hg hd.le (by decide : 2 ≠ 0)
  simp only [Between,lt_div_iff₀ he,div_lt_iff₀ he]
  have h₃ := mul_lt_mul_of_pos_left h₁ ha
  have h₄ := mul_lt_mul_of_pos_left h₁ hd
  have h₇ := mul_le_mul_of_nonneg_right (hl.trans hr) (sq_nonneg a)
  have h₈ := mul_le_mul_of_nonneg_right (hl.trans hr) (sq_nonneg d)
  constructor <;> constructor <;> linarith only [ht,hu,h₃,h₄,h₇,h₈,he]

theorem triple (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    27*(a*b*d) ≤ (a+b+d)^3 := by
  have h₁ : 3*(a*b+b*d+d*a) ≤ (a+b+d)^2 := by
    linarith only [sq_nonneg (a-b),sq_nonneg (b-d),sq_nonneg (d-a)]
  have h₂ : 3*(a*b*d)*(a+b+d) ≤ (a*b+b*d+d*a)^2 := by
    linarith only [sq_nonneg (a*b-b*d),sq_nonneg (b*d-d*a),sq_nonneg (d*a-a*b)]
  apply le_of_mul_le_mul_right _ (show 0 < a+b+d by positivity)
  linarith only [h₂,pow_le_pow_left₀ (by positivity) h₁ 2]

theorem central (ha : 0 < a) (hl : a ≤ b) (hr : b ≤ d) (hg : d < 4*a)
    (hu : 0 ≤ u) (hv : u ≤ a+b+d) :
    Between (((a+b+d+u)/6)^3/(a*b*d)) := by
  have hb := ha.trans_le hl
  have hd := hb.trans_le hr
  have he : 0 < a*b*d := by positivity
  refine ⟨(lt_div_iff₀ he).mpr ?_,lt_of_le_of_lt ?_ (extremes ha hl hr hg).2.2⟩
  · have h₁ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (a := a+b+d) hu) 3
    linarith only [he,triple ha hb hd,h₁]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) he.le

end
end Tidal.Projection
