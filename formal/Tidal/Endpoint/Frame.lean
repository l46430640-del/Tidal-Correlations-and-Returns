import Tidal.LocalWave.Limit
import Tidal.Vacuum.Rates
import Tidal.Taub.Nonflat

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}

/-- U, D, and the four derivatives c ∂ₓU in lapse units. -/
abbrev Probe := (Fin 4 → ℝ) × ℝ × (Fin 4 → ℝ)

def sample (w : Wave) (t x : ℝ) : Probe :=
  (w.rates t x,LocalWave.D (w.y t x),w.scaled t x)

def settled (g : ℝ) : Probe := (rest g,0,0)

def frame (p : Probe) :=
  Vacuum.full (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1
    (p.2.2 0) (p.2.2 1) (p.2.2 2) (p.2.2 3)

def L (p : Probe) := tr (frame p).u

def expansion (p : Probe) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2*L p)⁻¹ • !![-p.1 0,-p.1 1,0; -p.1 1,2+p.1 0,-p.2.1; 0,-p.2.1,2*(L p-1)]

def tidal (p : Probe) : Mat :=
  ((L p:ℂ)^2)⁻¹ • Matrix.of (W (frame p).u (frame p).b).entry

def strength (f : ℂ → ℝ) (M : Mat) :=
  Real.sqrt (∑ i, ∑ j, f (M i j) ^ 2)

def electric (p : Probe) := strength Complex.re (tidal p)
def magnetic (p : Probe) := strength Complex.im (tidal p)
def index (p : Probe) := special (tidal p)

theorem actual (p : Probe) : Frame.Vacuum (frame p) ∧
    tidal p = ((L p:ℂ)^2)⁻¹ • Matrix.of (Weyl (frame p)) := by
  have h : Equations (frame p) := Vacuum.equations ..
  refine ⟨h.vacuum,?_⟩
  have hw : Weyl (frame p) = (W (frame p).u (frame p).b).entry :=
    funext fun i => funext fun j => h.weyl i j
  rw [hw]
  rfl

theorem bound (p : Probe) : 3/4 ≤ L p := by
  simp only [L,frame,Vacuum.full,Vacuum.form,tr]
  nlinarith only [sq_nonneg (p.1 0+1),sq_nonneg (p.1 1),sq_nonneg (p.1 2),
    sq_nonneg (p.1 3),sq_nonneg (p.2.1)]

theorem positive (p : Probe) : 0 < L p := lt_of_lt_of_le (by norm_num) (bound p)

theorem probe_limit (h : w.Limit x g n b) :
    Tendsto (Function.uncurry (sample w)) (approaching x) (𝓝 (settled g)) :=
  (tendsto_pi_nhds.mpr h.values).prodMk_nhds
    (h.twist.prodMk_nhds (tendsto_pi_nhds.mpr h.scales))

end
end Tidal.Endpoint
