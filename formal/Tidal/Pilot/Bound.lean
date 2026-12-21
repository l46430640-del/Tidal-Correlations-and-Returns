import Tidal.Pilot.Flight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}

theorem slope (h : Smooth P F) : Smooth P (ang F) := by
  refine ⟨Evolve.diff_smooth h.smooth _,fun t x => ?_⟩
  have hx (y : ℝ) := angular (h.smooth.differentiable (by simp) (t,y))
  have hd := HasDerivAt.comp_add_const x P (f := fun y => F (t,y)) (hx (x+P))
  rw [show (fun y => F (t,y+P)) = (fun y => F (t,y)) from funext (h.loop t)] at hd
  exact hd.unique (hx x)

theorem strip_bound (hp : 0 < P) (hc : Continuous F)
    (hl : ∀ t, Function.Periodic (fun x => F (t,x)) P) (A B : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc A B, ∀ x, F (t,x) ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := A) (b := B)).prod
    (isCompact_Icc (a := 0) (b := P))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|,abs_nonneg _,fun t ht x => ?_⟩
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hp x 0
  rw [zero_add] at hi
  have he := hM (t,x-i • P) ⟨ht,Ico_subset_Icc_self hi⟩
  rw [norm_eq_abs,show F (t,x-i • P) = F (t,x) from (hl t).sub_zsmul_eq i] at he
  exact (le_abs_self _).trans (he.trans (le_abs_self M))

namespace Form

def ceiling (h : Form) (p : Point) :=
  h.speed p + (|ang h.l p|+|ang h.m p|+|ang h.k p|+|h.push p|) + |ang h.speed p|

variable (hv : Valid P h)
include hv

theorem uniform (hp : 0 < P) (A B : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ Icc A B, ∀ x, h.speed (t,x) ≤ M ∧
      ∀ ρ, |h.force (t,x) ρ| ≤ M*(1+|ρ|) := by
  have hL := Pilot.slope hv.l
  have hM := Pilot.slope hv.m
  have hK := Pilot.slope hv.k
  have hS := Pilot.slope hv.speed
  have hc : Continuous h.ceiling :=
    (hv.speed.smooth.continuous.add (((hL.smooth.continuous.abs.add
      hM.smooth.continuous.abs).add hK.smooth.continuous.abs).add
      hv.push.smooth.continuous.abs)).add hS.smooth.continuous.abs
  have hl (t : ℝ) : Function.Periodic (fun x => h.ceiling (t,x)) P := by
    intro x
    have eq {F : Scalar} (h : Smooth P F) : F (t,x+P) = F (t,x) := h.loop _ _
    change h.ceiling (t,x+P) = h.ceiling (t,x)
    rw [ceiling,ceiling,eq hv.speed,eq hL,eq hM,eq hK,eq hv.push,eq hS]
  obtain ⟨M,hp',hb⟩ := strip_bound hp hc hl A B
  refine ⟨M,hp',fun t ht x => ?_⟩
  have he := hb t ht x
  have hy := hv.causal (t,x)
  have hn : 0 ≤ |ang h.l (t,x)|+|ang h.m (t,x)|+|ang h.k (t,x)|+|h.push (t,x)| := by positivity
  rw [ceiling] at he
  refine ⟨by linarith only [hn,he,abs_nonneg (ang h.speed (t,x))], fun ρ => ?_⟩
  have hw : |ang h.speed (t,x)| ≤ M := by linarith only [he,hn,hy]
  apply (estimate (hv.positive _) _).trans
  linarith only [mul_le_mul_of_nonneg_right hw (abs_nonneg ρ),
    he,abs_nonneg (ang h.speed (t,x)),hy]

end Form

end
end Tidal.Pilot
