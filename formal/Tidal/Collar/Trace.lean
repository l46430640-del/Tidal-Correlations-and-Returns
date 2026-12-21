import Tidal.Collar.Piece

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Takeoff Realize LocalWave
open scoped ContDiff ENat
variable {a b : Piece} {x A r C : ℝ} {m k : ℕ} {w : Wave}

def trace (w : Wave) (A : ℝ) : Piece :=
  ⟨fun j => measured w A (some j),measured w A none,w.q A⟩

theorem restrict_smooth {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici A ×ˢ Ioo (-R) R)) (hx : |x| < R) :
    ContDiffAt ℝ ∞ (fun z => f (A,z)) x := by
  have he : ContDiffOn ℝ ∞ (fun z => f (A,z)) (Ioo (-R) R) :=
    hf.comp (show ContDiffOn ℝ ∞ (fun z => (A,z)) (Ioo (-R) R) by fun_prop)
      (fun _ hz => ⟨mem_Ici.mpr le_rfl,hz⟩)
  exact he.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))

theorem trace_valid (h : RegularOn A r w) (hx : |x| ≤ r) (he : w.At A A x) :
    (trace w A).Valid x := by
  obtain ⟨R,hR,hu,_⟩ := h
  have hf (j) := restrict_smooth (hu.1 j) (hx.trans_lt hR)
  refine ⟨?_,hf .d,restrict_smooth hu.2 (hx.trans_lt hR),Real.exp_pos _,he.space_q.deriv,?_⟩
  · intro j
    cases j with
    | n => exact (hf .l).exp
    | w => exact hf .w
    | f => exact hf .f
    | M => exact hf .m
    | F => exact hf .p
  · have hh := he.constraint
    rw [momentum,← he.slope] at hh
    exact hh

theorem trace_full (h : RegularOn A r w) (hr : 0 < r)
    (he : LocalModel (encode m b.p (b.d 0)) A (b.q 0) r C k w)
    (hb : ∀ᶠ x in 𝓝 0, b.Valid x) : Piece.Full m (trace w A) b := by
  have ha : ∀ᶠ x in 𝓝 (0:ℝ), (trace w A).Valid x := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hx
    exact trace_valid h hx.le (he.exact x hx.le A le_rfl)
  refine Piece.Match.full ⟨?_,?_,he.potential⟩ ha hb
  · intro j
    refine ⟨ha.self_of_nhds.smooth j,hb.self_of_nhds.smooth j,fun l hl => ?_⟩
    exact he.match_data (some (j,⟨l,hl⟩))
  · have hu := he.match_data none
    rw [order,iteratedDeriv_zero] at hu
    exact hu

end
end Tidal.Collar
