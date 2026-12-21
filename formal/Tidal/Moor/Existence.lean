import Tidal.Moor.Unit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}

def undo (P A : ℝ) (v : Sheet) : Sheet := fun p => resize P⁻¹ (row v (p.1-A)) p.2

theorem slices {ρ : ℝ → ℝ} (h : Driven v ρ P) (t : ℝ) : ContDiff ℝ ∞ (row v t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Run.restore (hp : 0 < P) (h : Run 1 0 (resize P f) v) (A : ℝ) :
    Run P A f (undo P A v) := by
  have hr (s) : row (undo P A v) s = resize P⁻¹ (row v (s-A)) := rfl
  refine ⟨⟨?_,fun s => ?_,fun s x i => ?_⟩,?_,fun t => ?_⟩
  · apply contDiff_pi.mpr
    intro i
    exact ((contDiff_pi.mp h.driven.smooth i).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : Weaver.Point => (p.1-A,P⁻¹*p.2)))).sub contDiff_const
  · rw [hr]
    intro x; funext i
    rw [resize,resize,mul_add,inv_mul_cancel₀ hp.ne',h.driven.period]
  · have hd := h.driven.law (s-A) (P⁻¹*x) i
    rw [one_mul] at hd
    rw [hr,one_mul,lift_rhs (inv_pos.mpr hp) (slices h.driven _)]
    exact (((hd.comp s ((hasDerivAt_id' s).sub_const A)).sub_const (shift P⁻¹ i))).congr_deriv
      (mul_one _)
  · rw [hr,sub_self,h.start,invert hp]
  · rw [hr]
    exact lift_balance (inv_pos.mpr hp) (slices h.driven _) (h.balanced _)

theorem Ready.exists_run (h : Ready P f) (A : ℝ) : ∃ v, Run P A f v := by
  obtain ⟨v,hv⟩ := h.one.slab
  exact ⟨_,hv.restore h.period A⟩

def follow (v : Sheet) (o : Turn.Orbit) (κ : ℝ) : Sheet := fun p => v (Barrier.clock o κ p.1,p.2)

theorem Run.follow_clock (h : Run P A f v) (o : Turn.Orbit) (κ : ℝ) :
    Driven (follow v o κ) (Barrier.rate o) P := by
  refine ⟨h.driven.smooth.comp (((Barrier.smooth_clock o κ).comp contDiff_fst).prodMk contDiff_snd),
    fun s => h.driven.period (Barrier.clock o κ s),fun s x i => ?_⟩
  have ht := h.driven.law (Barrier.clock o κ s) x i
  rw [one_mul] at ht
  exact (ht.comp s (Barrier.dclock o κ s)).congr_deriv (mul_comm _ _)

end
end Tidal.Moor
