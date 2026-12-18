import Tidal.Data.Geometry

open Set Filter Topology Real
namespace Tidal.Intrinsic
noncomputable section
open Tidal.Frame Tidal.Data Axis
open scoped Classical ContDiff

/-! Intrinsic geometry of the initial slice. Only the transverse
direction differentiates the coefficients of the spatial coframe. -/

abbrev Index := Fin 3

def triad (u : Flux.Base) (c x : ℝ) : Index → Frame.Vector :=
  ![⟨0,1,0,0⟩,⟨0,-Q u c x/area u,1/area u,0⟩,⟨0,0,0,1/width u⟩]

def dir (u : Flux.Base) (c x : ℝ) (i : Index) (f : ℝ → ℝ) :=
  (triad u c x i).b*deriv f x

theorem dual (u : Flux.Base) (c x : ℝ) (i j : Index) :
    basis u c x (triad u c x i) (space j) = if i = j then 1 else 0 := by
  have := area_pos u
  have := width_pos u
  fin_cases i <;> fin_cases j <;> norm_num [basis,triad,space] <;> field_simp
  ring

theorem tangential (u : Flux.Base) (c x : ℝ) (i : Index) :
    (triad u c x i).o = 0 := by fin_cases i <;> rfl

def along (u : Flux.Base) (c x : ℝ) (i j : Index) : Frame.Vector :=
  let v := fun y => triad u c y j
  ⟨0,dir u c x i (fun y => (v y).x),dir u c x i (fun y => (v y).y),
    dir u c x i (fun y => (v y).b)⟩

def bracket (u : Flux.Base) (c x : ℝ) (i j k : Index) :=
  basis u c x (along u c x i j) (space k) - basis u c x (along u c x j i) (space k)

def signs (i j k : Index) : ℝ :=
  if (i,j,k) = (1,2,0) then 1 else if (i,j,k) = (2,1,0) then -1 else 0

theorem along_eq (u : Flux.Base) (c x : ℝ) (i j : Index) :
    along u c x i j =
      ⟨0,if i = 2 ∧ j = 1 then -F u x/ell u else 0,0,0⟩ := by
  have := area_pos u
  have := width_pos u
  have h := (gradQ u c x).deriv
  fin_cases i <;> fin_cases j <;> simp [along,dir,triad,h,ell]
  all_goals field_simp

theorem bracket_eq (u : Flux.Base) (c x : ℝ) (i j k : Index) :
    bracket u c x i j k = F u x/ell u * signs i j k := by
  rw [bracket,along_eq,along_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [signs,basis,space] <;> ring

end
end Tidal.Intrinsic
