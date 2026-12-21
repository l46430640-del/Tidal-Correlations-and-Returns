import Tidal.Takeoff.Agree
import Tidal.Realize.Inputs
import Tidal.Jets.Slice
import Mathlib.Analysis.Complex.CauchyIntegral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Jets Realize
open scoped ContDiff
variable {f g : ℝ → ℝ} {m n k : ℕ} {F G : Domain m → ℂ}

theorem line_smooth (h : Local 0 F) : ContDiffAt ℝ ∞ (onLine F 0) 0 := by
  let u (z : ℂ) := F (z,0)
  have ha : AnalyticAt ℂ u 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hm : Tendsto (fun z : ℂ => (z,(0:Params m))) (𝓝 0) (𝓝 0) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hm.eventually h] with z hz
    exact hz.comp (f := fun z => (z,0)) z (differentiableAt_id.prodMk (differentiableAt_const _))
  have hc : ContDiffAt ℂ ∞ u 0 := ha.contDiffAt
  have hr : ContDiffAt ℝ ∞ u ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hc.restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp (0:ℝ)
    (hr.comp (0:ℝ) Complex.ofRealCLM.contDiff.contDiffAt)

structure Contact (n : ℕ) (f : ℝ → ℝ) (F : Domain m → ℂ) : Prop where
  holo : Local 0 F
  real : RealOn {p | Disk.IsReal p} F
  jets : Agree 0 n f (onLine F 0)

namespace Contact

theorem real_trace (h : Contact n f F) (t : ℝ) :
    (onLine F 0 t:ℂ) = F (t,0) :=
  Complex.ext rfl (h.real ((t:ℂ),0) rfl Disk.IsReal.zero).symm

theorem value (h : Contact n f F) (hn : 0 < n) :
    F 0 = (f 0:ℂ) := by
  rw [h.jets.value hn,h.real_trace,Complex.ofReal_zero]
  rfl

theorem mono (h : Contact n f F) (hk : k ≤ n) : Contact k f F :=
  ⟨h.holo,h.real,h.jets.mono hk⟩

theorem add (h : Contact n f F) (l : Contact n g G) : Contact n (f+g) (F+G) :=
  ⟨h.holo.add l.holo,h.real.add l.real,h.jets.add l.jets⟩

theorem sub (h : Contact n f F) (l : Contact n g G) : Contact n (f-g) (F-G) :=
  ⟨h.holo.sub l.holo,h.real.sub l.real,h.jets.sub l.jets⟩

theorem mul (h : Contact n f F) (l : Contact n g G) : Contact n (f*g) (F*G) := by
  refine ⟨h.holo.mul l.holo,h.real.mul l.real,
    (h.jets.mul l.jets).congr EventuallyEq.rfl (.of_forall fun t => ?_)⟩
  change (F (t,0)*G (t,0)).re = onLine F 0 t * onLine G 0 t
  rw [← h.real_trace,← l.real_trace,← Complex.ofReal_mul,Complex.ofReal_re]

theorem div (h : Contact n f F) (l : Contact n g G) (hg : g 0 ≠ 0) (hn : 0 < n) :
    Contact n (f/g) (F/G) := by
  have hu : UnitAt 0 G := ⟨l.holo,by rw [l.value hn]; exact Complex.ofReal_ne_zero.mpr hg⟩
  refine ⟨h.holo.div hu,h.real.div l.real,
    (h.jets.div l.jets hg hn).congr EventuallyEq.rfl (.of_forall fun t => ?_)⟩
  change (F (t,0)/G (t,0)).re = onLine F 0 t / onLine G 0 t
  rw [← h.real_trace,← l.real_trace,← Complex.ofReal_div,Complex.ofReal_re]

theorem lower (h : Contact (n+1) f F) :
    Contact n (deriv f) (D (axis (Params m)) F) := by
  refine ⟨h.holo.derivative _,h.real.spatial,h.jets.lower.congr EventuallyEq.rfl ?_⟩
  have hm : Tendsto (fun z : ℝ => ((z:ℂ),(0:Params m))) (𝓝 0) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.prodMk (continuous_const (y := (0:Params m)))).tendsto 0
  filter_upwards [hm.eventually h.holo] with t ht
  exact (line_deriv ht).deriv.symm

theorem const (c : ℝ) : Contact (m := m) n (fun _ => c) (fun _ => (c:ℂ)) :=
  ⟨.const _ _,fun _ _ _ => rfl,.refl contDiffAt_const n⟩

end Contact

end
end Tidal.Takeoff
