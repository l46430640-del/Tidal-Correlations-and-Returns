import Tidal.Alternation.Tail

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section

open Mixing

/-- A lower bound chosen to telescope on the very next digit. -/
def gain (y : ℝ) := 2/(1+y)-5*y*(2+y)/(1+y)^2

def credit (t : ℝ) := 5/(31*(3+t))

variable {t y : ℝ}

theorem credit_pos (ht : t ∈ I) : 0 < credit t := by
  have := ht.1
  unfold credit
  positivity

-- Homogenize in t and 1-t. Every coefficient is nonnegative.
set_option maxHeartbeats 800000 in
private theorem certificate {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    let m := t+u
    let r := 1+y
    let s := 2+y
    let X := (5*t+3*u)*r+2*m
    let Y := (5*t+3*u)*s+2*m
    let Z := 7*t+5*u+2*m*y
    let E := 3*X^2+(r*m)^2
    let F := 3*Y^2+(s*m)^2
    let G := 4*Z^2+m^2
    0 ≤ 31*(4*t+3*u)*r*(6*X*s*F*G+6*Y*r*E*G-8*Z*r*s*E*F)
      -(10*r-25*y*s)*s*E*F*G := by
  dsimp only
  ring_nf
  positivity

private theorem lower {v : ℝ} (hv : 0 < v) (ht : t ∈ I) :
    approx 3 (2+1/v+t)/v^2 =
      let X := (3+2*t)*v+2
      6*X/(v*(3*X^2+v^2)) := by
  dsimp only [approx]
  have := ht.1
  field_simp
  ring

private theorem rational (ht : t ∈ I) (hy : 0 ≤ y) :
    credit t * gain y ≤ approx 3 (2+1/(1+y)+t)/(1+y)^2 +
      approx 3 (2+1/(2+y)+t)/(2+y)^2 - approx 4 (3+y+t) := by
  have hp := certificate ht.1 (sub_nonneg.mpr ht.2) hy
  have ht' := ht.1
  rw [show t+(1-t)=1 by ring,show 5*t+3*(1-t)=3+2*t by ring,
    show 7*t+5*(1-t)=5+2*t by ring,show 4*t+3*(1-t)=3+t by ring] at hp
  rw [lower (by positivity) ht,lower (by positivity) ht]
  dsimp only [credit,gain,approx]
  field_simp
  linarith only [hp]

theorem margin (ht : t ∈ I) (hy : 0 ≤ y) :
    credit t * gain y ≤ squares (2+1/(1+y)+t)/(1+y)^2 +
      squares (2+1/(2+y)+t)/(2+y)^2 - squares (3+y+t) := by
  refine (rational ht hy).trans ?_
  have h := ht.1
  gcongr
  · exact (bounds (by linarith [show 0 < 1/(1+y) by positivity])).1
  · exact (bounds (by linarith [show 0 < 1/(2+y) by positivity])).1
  · exact (bounds (by linarith)).2

end
end Tidal.Alternation
