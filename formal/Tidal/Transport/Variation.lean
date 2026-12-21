import Tidal.Transport.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

theorem nonconstant {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hn : ¬∀ x y, f x = f y) :
    ∃ x d ε : ℝ, 0 < d ∧ 0 < ε ∧
      ∀ y, |x-y| < ε → d*|x-y| ≤ |f x-f y| := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  push Not at hn
  obtain ⟨a,b,hab⟩ := hn
  obtain ⟨x,_,he⟩ := Pulse.mean (g := deriv f) (t := b) (u := a)
    fun y _ => (hd y).hasDerivAt
  have hx : 0 < |deriv f x| :=
    abs_pos.mpr (right_ne_zero_of_mul (he ▸ sub_ne_zero.mpr hab : (a-b)*deriv f x ≠ 0))
  have hb := half_pos hx
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp
    (hc.continuous.abs.continuousAt (Ioi_mem_nhds (half_lt_self hx)))
  refine ⟨x,_,ε,hb,hε,fun y hy => ?_⟩
  obtain ⟨z,hz,hm⟩ := Pulse.mean (g := deriv f) (t := y) (u := x)
    fun w _ => (hd w).hasDerivAt
  have hi : z ∈ ball x ε := by
    apply (convex_ball x ε).ordConnected.uIcc_subset
    · rwa [mem_ball,dist_comm,Real.dist_eq]
    · exact mem_ball_self hε
    exact hz
  have hu : |deriv f x|/2 < |deriv f z| := hh hi
  rw [hm,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem difference (ht : 0 ≤ t) {m : ℝ} (hμ : z.1.1 = ![0,m]) :
    let v := flow s (r.clock t) z
    let w := finish s z
    |m| * |s.b 1 (w.1.2 0)-s.b 1 (v.1.2 0)| ≤
      |v.1.2 1-w.1.2 1| + exp (-r.clock t)*r.o.h t /s.K := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have he := h.estimate g (h.after ht) z.1.1 z.1.2
  rw [Reference.left (h.zero.le.trans ht),error,← h.terminal hw g z,rest,
    show (finish s z).1.1 = z.1.1 by rw [(h.coordinates hw z).1]] at he
  let v := flow s (r.clock t) z
  let w := finish s z
  let F := fun x => Marked.pairing z.1.1 (final s r g x)
  have hv : F (w.1.2 0)-F (v.1.2 0) = m*(s.b 1 (w.1.2 0)-s.b 1 (v.1.2 0)) := by
    simp only [F,hμ,final,Marked.pairing,Matrix.cons_val]
    ring
  have hg : gain (z.1.1 0) = 1 := by simp [gain,hμ]
  rw [hg,one_mul,mul_comm] at he
  have hb : |v.1.2 1-F (v.1.2 0)-(w.1.2 1-F (w.1.2 0))| ≤ exp (-r.clock t)*r.o.h t/s.K :=
    (le_div_iff₀ s.positive).mpr he
  dsimp only
  rw [← abs_mul,← hv,show F (w.1.2 0)-F (v.1.2 0) =
    -(v.1.2 1-w.1.2 1)+(v.1.2 1-F (v.1.2 0)-(w.1.2 1-F (w.1.2 0))) by ring]
  exact (abs_add_le ..).trans (add_le_add (abs_neg _).le hb)

end Radial

end
end Tidal.Transport
