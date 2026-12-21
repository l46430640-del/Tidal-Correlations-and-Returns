import Tidal.Isolation.Zeros
import Tidal.Isolation.Motion
import Tidal.Particle.Integrals
import Tidal.MotionPeak.Extremum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real Turn Turn.State Tidal.Frame Particle Tides
variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {t : ℝ}

theorem stationary {f : ℝ → ℝ} (hf : ContDiffOn ℝ ω f (Ici 0))
    (hn : ∃ t > 0, ¬IsLocalMax f t) (T : ℝ) :
    {t ∈ Icc 0 T | IsLocalExtr f t}.Finite := by
  obtain ⟨y,he,hy⟩ := extension hf
  have ha : ∃ t ≥ 0, deriv y t ≠ 0 := by
    by_contra! h
    obtain ⟨t,ht,hn⟩ := hn
    have hs (s : ℝ) (hp : 0 ≤ s) : f s = y 0 := by
      rw [he hp]
      apply Particle.constant hp
      intro x hx
      exact (h x hx) ▸ (hy x hx).differentiableAt.hasDerivAt
    apply hn
    filter_upwards [Ici_mem_nhds ht] with r hr
    exact ((hs r hr).trans (hs t ht.le).symm).le
  have hc : ContDiffOn ℝ ω (deriv y) (Ici 0) :=
    fun t ht => (hy.deriv t ht).contDiffAt.contDiffWithinAt
  apply ((finite hc ha T).insert 0).subset
  intro t ht
  rcases ht.1.1.eq_or_lt with heq|hp
  · exact .inl heq.symm
  have hh : f =ᶠ[𝓝 t] y := eventuallyEq_of_mem (Ici_mem_nhds hp) he
  exact .inr ⟨ht.1,ht.2.hasDerivAt_eq_zero
    ((hy t ht.1.1).differentiableAt.hasDerivAt.congr_of_eventuallyEq hh)⟩

theorem coordinates (h : Geodesic o γ u) :
    ContDiffOn ℝ ω (fun t => (chart o t,reduce o γ u t)) (Ici 0) := by
  let a := given o 0 (γ 0) (u 0)
  apply autonomous (f := joint a) _ (fun _ => (Particle.smooth _).contDiffAt)
  intro t ht
  have hv := h.zero.le.trans ht
  rw [joint,move,Sky.from_chart hv]
  exact (chart_deriv o hv).prodMk ((h.flight 0).law _ ht)

theorem angle (h : Geodesic o γ u) : ContDiffOn ℝ ω γ (Ici 0) :=
  (contDiff_apply ℝ ℝ 0).comp_contDiffOn (coordinates h).snd

theorem length (h : o.a = 0) (ha : ContDiffOn ℝ ω γ (Ici 0)) :
    ContDiffOn ℝ ω (MotionPeak.length o γ) (Ici 0) := by
  have hx : ContDiffOn ℝ ω (chart o) (Ici 0) :=
    autonomous (f := State.field) (fun _ ht => chart_deriv o (h.le.trans ht))
      (fun _ => State.smooth.contDiffAt)
  have hs : ContDiffOn ℝ ω o.s (Ici 0) :=
    (contDiff_apply ℝ ℝ 1).comp_contDiffOn hx
  have hc : ContDiffOn ℝ ω (fun t => cone (o.s t) (γ t)) (Ici 0) :=
    hs.cosh.sub (ha.cos.mul hs.sinh)
  exact contDiffOn_const.div (hc.sqrt (fun _ _ => (cone_pos ..).ne'))
    (fun _ _ => (sqrt_pos.mpr (cone_pos ..)).ne')

end
end Tidal.Isolation
