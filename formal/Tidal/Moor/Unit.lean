import Tidal.Moor.Period

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}

theorem Ready.prepare (h : Ready 1 f) : ∃ B, AreaWave.Data f B := by
  obtain ⟨B,hb⟩ := March.prepare h.smooth one_pos h.repeats
  refine ⟨B,hb,h.balanced,?_⟩
  let g (x : ℝ) := wave (fixed f) (0,x)
  have hm : Function.Periodic g 1 := by
    intro x
    simp only [g,wave,AreaWave.E,AreaWave.a,l,AreaWave.w,AreaWave.y,AreaWave.u,AreaWave.z,
      fixed,h.repeats x]
  have hf := h.smooth.continuous
  have hc : Continuous g := by
    change Continuous (fun x => energy f x/exp (f x 0))
    have hd (i : Fin 6) : Continuous (fun x => f x i) := (continuous_apply i).comp hf
    exact (((((((hd 2).add (hd 3)).div_const 2).pow 2).add
      ((((hd 2).sub (hd 3)).div_const 2).pow 2)).add
      ((((hd 4).add (hd 5)).div_const 2).pow 2)).add
      ((((hd 4).sub (hd 5)).div_const 2).pow 2)).div (hd 0).rexp (fun _ => exp_ne_zero _)
  obtain ⟨x,hx⟩ := h.active
  have ht := hm.intervalIntegral_add_eq 0 x
  rw [zero_add] at ht
  unfold initialWave mean
  rw [ht]
  apply intervalIntegral.integral_pos (by linarith) hc.continuousOn (fun _ _ => wave_nonneg ..)
  exact ⟨x,left_mem_Icc.mpr (by linarith),div_pos hx (exp_pos _)⟩

theorem Ready.slab (h : Ready 1 f) : ∃ u, Run 1 0 f u := by
  obtain ⟨_,hd⟩ := h.prepare
  obtain ⟨u,hs,hc⟩ := global_wave hd
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun p => hs.smooth (mem_univ p.1)
  have hi (p : Weaver.Point) (i : Fin 6) : ContDiffAt ℝ ∞ (fun q => u q i) p :=
    (contDiff_pi.mp hu i).contDiffAt
  refine ⟨u,⟨hu,fun s => hs.period (mem_univ s),fun s x i => ?_⟩,hs.initial,fun s x => ?_⟩
  · have hm := at_time (hi (s,x) i) (hs.coordT (mem_univ s) i)
    have he : deriv (col (row u s) i) x = March.dx u (s,x) i :=
      (at_angle (hi (s,x) i) (hs.coord (mem_univ s) X i)).deriv
    rw [one_mul,rhs,he]
    exact hm
  · have he : deriv (col (row u s) 1) x = Weaver.ang (AreaWave.b u) (s,x) :=
      (Weaver.angular ((hi (s,x) 1).differentiableAt (by simp))).deriv
    rw [he]
    exact hc (s,x)

end
end Tidal.Moor
