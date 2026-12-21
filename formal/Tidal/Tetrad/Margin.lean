import Tidal.Tetrad.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

theorem drift (h : Radial s r) (hw : Optical.Travel r.o l) (f : Later r.o a.o d)
    (ha : Controlled a C) (ht : 0 ≤ t) (μ q : Plane) :
    |r.angle (FreeFall.track s μ q (date r d t))-r.angle (limit s μ q)| ≤
      MotionPeak.allowance C (a.o.T t) := by
  have hv := geodesic h f μ q
  obtain ⟨x,hx,h₁⟩ := MotionPeak.travel ha.tail hv.zero.le (fun _ hy => MotionPeak.angular hv hy)
  rw [tendsto_nhds_unique hx (arrives h hw d μ q)] at h₁
  exact (h₁ _ ht).1

theorem budget (h : Radial s r) (hs : Survey r.o C) :
    ∀ᶠ T in atTop, ∀ μ q,
    |r.angle (FreeFall.track s μ q T)-r.angle (limit s μ q)| ≤ MotionPeak.allowance C (T-r.κ) := by
  obtain ⟨l,hw⟩ := travel hs
  obtain ⟨d,_,_,_,a,_,_,g⟩ := checkpoint hs.returns one_pos 0
  have f := g.later hs.zero rfl
  filter_upwards [r.time_late.eventually (eventually_ge_atTop d),
    eventually_ge_atTop (r.clock r.o.a)] with T ht hT μ q
  have hu := sub_nonneg.mpr ht
  have hx := drift h hw f g.control hu μ q
  have he : date r d (r.time T-d) = T := by rw [date,sub_add_cancel,Reference.right hT]
  rw [he,eq_sub_of_add_eq ((clock f hu).symm.trans he)] at hx
  exact hx

theorem margin (h : Radial s r) (hs : Survey r.o C) (hd : 0 < δ) :
    ∀ᶠ T in atTop, ∀ μ q, 3*δ ≤ |sin (r.angle (FreeFall.track s μ q T))| →
    2*δ ≤ |sin (r.angle (limit s μ q))| ∧ Observations s r C μ q := by
  have he : Tendsto (fun T => T-r.κ) atTop atTop :=
    tendsto_atTop_add_const_right _ (-r.κ) tendsto_id
  filter_upwards [budget h hs,he.eventually ((MotionPeak.small C).eventually_le_const hd)]
    with T ht hu μ q hx
  have hb := (abs_sub_abs_le_abs_sub ..).trans ((abs_sin_sub_sin_le ..).trans ((ht μ q).trans hu))
  have hh : 2*δ ≤ |sin (r.angle (limit s μ q))| := by linarith only [hb,hx]
  exact ⟨hh,away h hs (abs_pos.mp ((by positivity : 0 < 2*δ).trans_le hh))⟩

end
end Tidal.Tetrad
