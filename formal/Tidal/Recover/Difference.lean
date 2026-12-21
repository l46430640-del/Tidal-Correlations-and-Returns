import Tidal.Recover.Profile

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}

def pull (F : Scalar) (o : Orbit) (κ : ℝ) (r : Point) := F (Barrier.clock o κ r.1,r.2)
def df (g : Quadrature.World) (o : Orbit) (κ θ : ℝ) := pull g.f o κ-originalF o κ θ
def dq (g : Quadrature.World) (o : Orbit) (κ c θ : ℝ) := pull g.q o κ-originalQ o κ c θ
def dw (g : Quadrature.World) (o : Orbit) (κ θ : ℝ) :=
  pull (AreaWave.w g.v) o κ-AreaWave.w (Meridian.sheet o κ θ)
def du (g : Quadrature.World) (o : Orbit) (κ θ : ℝ) :=
  pull (AreaWave.u g.v) o κ-AreaWave.u (Meridian.sheet o κ θ)
def defect (g : Quadrature.World) (o : Orbit) (κ c θ : ℝ) (p : Point) :=
  pull g.q o κ p-exp (-df g o κ θ p)*originalQ o κ c θ p
def source (g : Quadrature.World) (o : Orbit) (κ c θ : ℝ) (p : Point) :=
  exp (-df g o κ θ p)*(originalZ o κ θ p*du g o κ θ p + dw g o κ θ p*originalQ o κ c θ p)

theorem smooth_pull (h : ContDiff ℝ ∞ F) (o : Orbit) (κ : ℝ) :
    ContDiff ℝ ∞ (pull F o κ) :=
  h.comp (((Barrier.smooth_clock o κ).comp contDiff_fst).prodMk contDiff_snd)

theorem smooth_df (h : Quadrature.Solution P g) (o : Orbit) (κ θ : ℝ) :
    ContDiff ℝ ∞ (df g o κ θ) :=
  (smooth_pull h.first.smooth o κ).sub (smoothF o κ θ)

theorem smooth_defect (h : Quadrature.Solution P g) (o : Orbit) (κ c θ : ℝ) :
    ContDiff ℝ ∞ (defect g o κ c θ) :=
  (smooth_pull h.second.smooth o κ).sub ((smooth_df h o κ θ).neg.exp.mul (smoothQ o κ c θ))

theorem df_time (h : Quadrature.Solution P g) (o : Orbit) (κ θ s x : ℝ) :
    HasDerivAt (fun v => df g o κ θ (v,x)) (Barrier.rate o s*dw g o κ θ (s,x)) s := by
  have ht := AreaWave.at_time h.first.smooth.contDiffAt (h.height (Barrier.clock o κ s,x))
  apply (((ht.comp s (Barrier.dclock o κ s))).sub (originalF_time o κ θ s x)).congr_deriv
  simp only [dw,pull,Pi.sub_apply]
  ring

theorem defect_time (h : Quadrature.Solution P g) (o : Orbit) (κ c θ s x : ℝ) :
    HasDerivAt (fun v => defect g o κ c θ (v,x))
      (Barrier.rate o s*source g o κ c θ (s,x)) s := by
  have ht := AreaWave.at_time h.second.smooth.contDiffAt (h.potential (Barrier.clock o κ s,x))
  apply ((ht.comp s (Barrier.dclock o κ s)).sub
    ((df_time h o κ θ s x).fun_neg.exp.mul (originalQ_time o κ c θ s x))).congr_deriv
  have hz : Quadrature.factor g.f (Barrier.clock o κ s,x) =
      exp (-df g o κ θ (s,x))*originalZ o κ θ (s,x) := by
    rw [originalZ,← exp_add]
    simp only [Quadrature.factor,df,pull,Pi.sub_apply]
    congr 1; ring
  simp only [Quadrature.flux,hz,source,du,pull,Pi.sub_apply]
  ring

theorem waves (h : Moor.Close o κ θ t k g.v) (h₀ : o.a ≤ t)
    (hs : s ∈ Icc (Barrier.start o t) 0) (x : ℝ) :
    Control 1 k x (cut (dw g o κ θ) s) (exp (-4*clock o κ t)) ∧
    Control 1 k x (cut (du g o κ θ) s) (exp (-4*clock o κ t)) := by
  have hi := h _ (Barrier.range h₀ hs) x
  have hp := (Amplify.half (hi 2) (hi 3)).1
  have hq := (Amplify.half (hi 4) (hi 5)).1
  constructor
  · apply hp.cong
    filter_upwards with y
    simp only [cut,dw,pull,AreaWave.w,Meridian.sheet,Barrier.clock,Pi.sub_apply,Amplify.col,row]
    ring
  · apply hq.cong
    filter_upwards with y
    simp only [cut,du,pull,AreaWave.u,Meridian.sheet,Barrier.clock,Pi.sub_apply,Amplify.col,row]
    ring

end
end Tidal.Recover
