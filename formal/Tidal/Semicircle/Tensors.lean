import Tidal.Semicircle.Coordinates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

variable {w' : Coordinates} {h z N : ℝ}
open Matrix

def entries (p : Coordinates) : Polar :=
  ⟨p 0,p 2,p 1,p 3,p 4,p 5,p 6,p 7⟩

def light (p : Coordinates) : Mat :=
  (Tides.phase (entries p)/4) • A (entries p)

def tensors (p : Coordinates) (i j : Fin 3) := (light p i j,expansion (entries p) i j)

@[local fun_prop] private theorem smooth_cast : ContDiff ℝ 1 Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem smooth : ContDiff ℝ 1 tensors := by
  have he (v : Coordinates) : Tides.phase (entries v) = ↑(v 6)+↑(v 7)*Complex.I :=
    (Complex.re_add_im (Tides.phase (entries v))).symm
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  apply ContDiff.prodMk
  · simp only [light,A,data,pencil,he]
    fin_cases i <;> fin_cases j <;> simp [entries,Sym.entry] <;> fun_prop
  fin_cases i <;> fin_cases j <;> simp [expansion,space,gamma,tr,Polar.rates,entries] <;> fun_prop

theorem estimate :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {p q : Coordinates} {η : ℝ},
      ‖q‖ ≤ 1 → η ∈ Icc (0:ℝ) 1 → ‖p-q‖ ≤ 2*η →
      ∀ m n, ‖light p m n-light q m n‖ ≤ L*η ∧
        |expansion (entries p) m n-expansion (entries q) m n| ≤ L*η := by
  have hl : LocallyLipschitzOn (closedBall (0:Coordinates) 3) tensors := by
    intro v hv
    obtain ⟨L,S,hs,hL⟩ := smooth.contDiffAt (x := v) |>.exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hs,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_closedBall ..)
  refine ⟨1+2*L,by simp,?_⟩
  intro p q η h₁ h h₂ m n
  have hx : p ∈ closedBall (0:Coordinates) 3 := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [h₁,h₂,norm_le_norm_sub_add p q,h.2]
  have hy : q ∈ closedBall (0:Coordinates) 3 := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [h₁]
  have he : ‖tensors p-tensors q‖ ≤ (1+2*L)*η := (hL.norm_sub_le hx hy).trans
    (by linarith only [h.1,mul_le_mul_of_nonneg_left h₂ L.coe_nonneg])
  have hh := (norm_le_pi_norm _ n).trans ((norm_le_pi_norm _ m).trans he)
  exact max_le_iff.mp hh

end
end Tidal.Semicircle
