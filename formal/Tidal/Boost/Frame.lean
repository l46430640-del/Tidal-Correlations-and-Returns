import Tidal.Boost.Blocks

open Set Filter Topology Real
namespace Tidal.Boost
noncomputable section
open Turn Tidal.Frame Frame.Axis Particle Tides
open scoped Classical Matrix

/-! The axes of the rotation-free boost in the area tetrad.
All four rows are real; the complex matrix below is obtained by
taking their exterior products. -/

def row (t x y b : ℝ) : Four
  | O => t
  | X => x
  | Y => y
  | B => b

def basis (v : Velocity) (r : ℝ) : Axis → Four
  | O => v.atAxis
  | X => row v.x (1+r*v.x*v.x) (r*v.x*v.y) (r*v.x*v.b)
  | Y => row v.y (r*v.y*v.x) (1+r*v.y*v.y) (r*v.y*v.b)
  | B => row v.b (r*v.b*v.x) (r*v.b*v.y) (1+r*v.b*v.b)

def gain (v : Velocity) := 1/(v.G+1)
def boost (v : Velocity) := basis v (gain v)

def spatialPart (v : Velocity) : Fin 3 → ℝ := ![v.x,v.y,v.b]

def cross (v : Velocity) : Fin 3 → Fin 3 → ℝ :=
  ![![0,-v.b,v.y],![v.b,0,-v.x],![-v.y,v.x,0]]

def matrix (v : Velocity) : Mat :=
  Matrix.of fun i j => ⟨(if i = j then v.G else 0) -
    gain v*spatialPart v i*spatialPart v j,cross v i j⟩

variable {v : Velocity} (h : v.unit)
include h

theorem identities :
    gain v*v.G-1 = -gain v ∧ 1+gain v*(v.x^2+v.y^2+v.b^2) = v.G ∧
      2*gain v+gain v^2*(v.x^2+v.y^2+v.b^2) = 1 := by
  have hp := h.1
  have he : gain v*(v.G+1) = 1 := one_div_mul_cancel (by positivity)
  have ha : 1+gain v*(v.x^2+v.y^2+v.b^2) = v.G := by
    linear_combination (v.G-1)*he - gain v*h.2
  exact ⟨by linear_combination he,ha,by linear_combination gain v*ha + he⟩

theorem orthonormal (i j : Axis) :
    Frame.inner (boost v i) (boost v j) = if i = j then sign j else 0 := by
  obtain ⟨_,he,hh⟩ := identities h
  cases i <;> cases j <;>
    simp [Frame.inner,boost,basis,row,Velocity.atAxis,sign] <;>
    first | linear_combination -h.2
          | linear_combination v.x*he
          | linear_combination v.y*he
          | linear_combination v.b*he
          | linear_combination v.x*v.x*hh
          | linear_combination v.x*v.y*hh
          | linear_combination v.x*v.b*hh
          | linear_combination v.y*v.y*hh
          | linear_combination v.y*v.b*hh
          | linear_combination v.b*v.b*hh

theorem electric_pair (i : Fin 3) :
    wedge (boost v (space i)) (boost v O) = matrix v i := by
  have he := (identities h).1
  funext j
  apply Complex.ext
  · let x := spatialPart v i
    let y := spatialPart v j
    have hh := congrArg (fun a => x*y*a) he
    unfold x y at hh
    fin_cases i <;> fin_cases j <;>
      simp [wedge,boost,space,basis,row,Velocity.atAxis,matrix,spatialPart] at hh ⊢ <;>
      linear_combination hh
  fin_cases i <;> fin_cases j <;>
    simp [wedge,boost,space,plus,minus,basis,row,Velocity.atAxis,matrix,cross] <;> ring

theorem magnetic_pair (i j : Fin 3) :
    wedge (boost v (plus i)) (boost v (minus i)) j = Complex.I*matrix v i j := by
  have he := (identities h).2.1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [wedge,boost,space,plus,minus,basis,row,matrix,cross,spatialPart] <;>
    first | ring1 | linear_combination he

theorem transform {d : Jet} (hd : Equations d) :
    observed d (boost v) = matrix v * Matrix.of (W d.u d.b).entry * (matrix v)ᵀ :=
  action_matrix hd (electric_pair h) (magnetic_pair h)

end
end Tidal.Boost
