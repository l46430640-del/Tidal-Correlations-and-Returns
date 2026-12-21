import Tidal.Focus.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

theorem repeats (s : Model) (T : ℝ) :
    Function.Periodic (fun x => s.theta (T,x)) s.P ∧
    Function.Periodic (fun x => s.N (T,x)) s.P ∧
    Function.Periodic (fun x => s.D (T,x)) s.P := by
  have hv (x) : s.g.v (T,x+s.P) = s.g.v (T,x) := s.solution.driven.period _ _
  have he (x) : s.g.f (T,x+s.P) = s.g.f (T,x) := s.solution.first.loop _ _
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩ <;>
    simp [Model.theta,s.sum_eq,tr,Model.rates,Vacuum.form,Model.N,Model.R,Model.D,Model.V,
      World.twist,AreaWave.b,w,u,y,AreaWave.z,hv,he]

theorem minimum (s : Model) (A : ℝ) :
    ∃ z ∈ Icc 0 s.P, 0 < s.theta (A,z) ∧ ∀ y, s.theta (A,z) ≤ s.theta (A,y) := by
  have hc : Continuous s.theta := by
    have he : s.theta = fun p => (1-normal s p)/s.N p := by
      ext p
      rw [Model.theta,s.sum_eq,normal]
      simp
    rw [he]
    exact (continuous_const.sub (normal s).smooth.continuous).div s.smooth_N.continuous
      (fun p => (s.Npos p).ne')
  obtain ⟨z,hz,hm⟩ := (isCompact_Icc (a := 0) (b := s.P)).exists_isMinOn
    (nonempty_Icc.mpr s.period.le) (f := fun y => s.theta (A,y))
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨z,hz,s.positive_expansion _,fun y => ?_⟩
  obtain ⟨m,hh,_⟩ := existsUnique_sub_zsmul_mem_Ico s.period y 0
  exact (hm (show y-m • s.P ∈ Icc 0 s.P from Ico_subset_Icc_self
    (by simpa using hh))).trans_eq ((repeats s A).1.sub_zsmul_eq ..)

end
end Tidal.Focus
