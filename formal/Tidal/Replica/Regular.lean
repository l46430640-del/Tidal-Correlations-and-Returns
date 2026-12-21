import Tidal.Replica.Drift
import Tidal.Sheets.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

namespace Reference

theorem smooth_clock (ht : r.o.a < t) : ContDiffAt ℝ ∞ r.clock t := by
  suffices h : ContDiffOn ℝ ∞ r.clock (Ioi r.o.a) from h.contDiffAt (Ioi_mem_nhds ht)
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ h => (clock_diff (mem_Ioi.mp h).le).differentiableAt.differentiableWithinAt,
    (Sheets.regular r.o).n.congr fun _ h => (clock_diff (mem_Ioi.mp h).le).deriv⟩

theorem smooth_time (ht : r.clock r.o.a < T) : ContDiffAt ℝ ∞ r.time T := by
  have he : MapsTo r.time (Ioi (r.clock r.o.a)) (Ioi r.o.a) :=
    fun t h => open_pull (p := (t,0)) h
  suffices h : ContDiffOn ℝ ∞ r.time (Ioi (r.clock r.o.a)) from h.contDiffAt (Ioi_mem_nhds ht)
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr r.continuous_time.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    have hh := (contDiffOn_infty.mp (Sheets.regular r.o).n k).comp ih he
    exact ⟨fun _ h => (time_diff h).differentiableAt.differentiableWithinAt,by simp,
      (hh.inv fun t _ => (r.o.npos (r.time_mem t)).ne').congr fun _ h => (time_diff h).deriv⟩

end Reference

def antiderivative (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

theorem antiderivative_diff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (antiderivative f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable ..)
    (hf.continuous.stronglyMeasurableAtFilter ..) hf.continuous.continuousAt

theorem antiderivative_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (antiderivative f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (antiderivative_diff hf x).differentiableAt,?_⟩
  rw [show deriv (antiderivative f) = f from funext fun x => (antiderivative_diff hf x).deriv]
  exact hf

theorem smooth_horizontal (s : Model) (r : Reference) (a : ℝ) :
    ContDiff ℝ ∞ (horizontal s r a) := by
  have hh : ContDiff ℝ ∞ s.G := contDiff_pi.mp s.field (.inr 0)
  have hg : ContDiff ℝ ∞ (fun x => s.G (r.site a x)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  unfold horizontal A₁ Reference.angle
  exact ContDiff.sub (by fun_prop) hg

theorem smooth_lateral (s : Model) (r : Reference) (a : ℝ) :
    ContDiff ℝ ∞ (lateral s r a) := by
  have hh : ContDiff ℝ ∞ s.H := contDiff_pi.mp s.field (.inr 1)
  exact contDiff_const.sub (hh.comp (contDiff_const.prodMk contDiff_id))

end
end Tidal.Replica
