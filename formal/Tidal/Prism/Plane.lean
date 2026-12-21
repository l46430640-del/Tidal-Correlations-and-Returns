import Tidal.Prism.Fields

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

open Matrix

section
variable {F : Type} [CommRing F] {c s : F}

def axes (c s : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1,0,0;0,c,-s;0,s,c]

theorem orthogonal (hu : c^2+s^2 = 1) :
    axes c s * (axes c s)ᵀ = 1 ∧ (axes c s)ᵀ * axes c s = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [axes,mul_apply,Fin.sum_univ_three,one_apply]
  all_goals first | ring1 | linear_combination hu

def back (c s : F) (D : Fin 3 → F) := (axes c s)ᵀ * Matrix.diagonal D * axes c s

theorem resolve (hu : c^2+s^2 = 1) (N b r y : F) :
    let n := N*c^2+(1-N)*s^2
    let w := -r*((2*N-1)*c*s)
    back c s ![y,b+r*N,b+r*(1-N)] =
      !![y,0,0;0,b+r*n,w;0,w,b+r*(1-n)] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [back,axes,mul_apply,Fin.sum_univ_three,Matrix.diagonal]
  all_goals first | ring1 | linear_combination b*hu | linear_combination (b+r)*hu

end

def triple (N y : ℝ) := ![y,N-y,1-N-y]

theorem rate_image (g : Rotation) (k d : ℝ) :
    rate (image g k d) = back g.c g.s (triple g.m.N (d*k*g.m.h/2)) := by
  let y := d*k*g.m.h/2
  have he : triple g.m.N y = ![y,-y+1*g.m.N,-y+1*(1-g.m.N)] := by
    simp [triple,sub_eq_neg_add]
  rw [show d*k*g.m.h/2 = y from rfl,he,resolve g.unit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rate,normal,image,expansion,space,gamma,tr,Polar.rates,
    Rotation.n,Rotation.D,g.start.2.1,g.start.2.2,y] <;> ring

end
end Tidal.Prism
