import Tidal.Summits.Coefficients

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

open Panorama

def normal (o : Orbit) (t θ : ℝ) := fromBalance (Optics.balance (Surge.observation o t θ))
def scalar (o : Orbit) (t θ : ℝ) := fromInvariant (quotient (Rigidity.scalar o (t,θ)))

theorem normal_eq (h : Peak a i t θ) :
    1 < normal a.o t θ ∧ mag (normal a.o t θ) = Rigidity.a₀ a.o t/(3*a.o.e t^2) :=
  let p := Surge.peak_balance h.active h.tilt_zero
  ⟨(balance p.1).1,(balance p.1).2.trans p.2⟩

theorem scalar_eq (h : Peak a i t θ) :
    1 < scalar a.o t θ ∧
    mix (scalar a.o t θ) = (Rigidity.a₀ a.o t-3*a.o.e t^2)/(6*|Passage.cross a.o t|) := by
  have hp : 0 < quotient (Rigidity.scalar a.o (t,θ)) :=
    div_pos (neg_pos.mpr (Surge.peak_negative h.active h.tilt_zero)) (abs_pos.mpr h.measurable)
  have hl := lapse_pos h.active θ
  refine ⟨(invariant hp).1,(invariant hp).2.trans ?_⟩
  rw [Passage.quotient,← mul_div_mul_left _ _ (by positivity : 8*lapse a.o t θ^4 ≠ 0),
    h.orientation,mul_neg,(Surge.peak_scalar h.active h.tilt_zero).1,neg_sub]

theorem even_mag (a : Train) (i : ℕ) :
    even (origin a i).H (origin a i).P/(3*((origin a i).P^2)^2) = mag (ratio a i) := by
  have hp : 0 < |(origin a i).P| := a.vpos i
  have hh : (origin a i).P ≠ 0 := abs_pos.mp hp
  change _ = mag ((origin a i).H/|(origin a i).P|)
  rw [mag,div_pow,sq_abs,even]
  field_simp

theorem odd_mix (a : Train) (i : ℕ) :
    (even (origin a i).H (origin a i).P-3*((origin a i).P^2)^2)/
      (6*|odd (origin a i).H (origin a i).P|) = mix (ratio a i) := by
  have hp : 0 < |(origin a i).P| := a.vpos i
  have hh : 0 < (origin a i).H := (a.vpos i).trans (a.vlt i)
  change _ = mix ((origin a i).H/|(origin a i).P|)
  rw [mix,odd,abs_mul,abs_of_nonneg (mul_nonneg hh.le (sq_nonneg _)),even,← sq_abs (origin a i).P]
  field_simp
  ring

end
end Tidal.Summits
