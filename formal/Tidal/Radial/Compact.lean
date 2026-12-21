import Tidal.Radial.History
import Tidal.Invariant.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Radial
noncomputable section
open scoped NNReal

open Real Turn Geometry Quadrature
variable {R ω c θ K A T x C : ℝ} {v : Flux.Screen}
  {b : Marked.Base} {s f : Model} {o : Orbit}

abbrev Parameters := ℝ × ℝ × Flux.Screen

def allowed (d : Parameters) :=
  0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 2 ∧ (d.2.2 0 ≠ 0 ∨ d.2.2 1 ≠ 0)

def normalized (d : Parameters) := (log d.2.1,chart d.1 d.2.1 d.2.2)

variable {D : Set Parameters}

theorem continuous (h : ∀ d ∈ D, allowed d) : ContinuousOn normalized D := by
  have hr : ContinuousOn (fun d : Parameters => log d.1) D :=
    continuous_fst.continuousOn.log fun d hd => (h d hd).1.ne'
  have hw : ContinuousOn (fun d : Parameters => log d.2.1) D :=
    continuous_snd.fst.continuousOn.log fun d hd => (h d hd).2.1.ne'
  have hv (i : Fin 4) : ContinuousOn (fun d : Parameters => d.2.2 i) D := by fun_prop
  refine hw.prodMk (continuousOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact hr.neg.sub hw
  · exact hv 0
  · exact hv 1
  · exact (hv 2).log fun d hd => (h d hd).2.2.1.ne'
  exact hv 3

/-- Both estimates in (1.7), with the parameters on the initial
slice expressed in the units of the observer. -/
theorem compact (hD : IsCompact D) (hv : ∀ d ∈ D, allowed d) :
    ∃ a > (0:ℝ), ∃ l > (0:ℝ), ∀ᶠ T in atTop,
    ∀ R ω v, (R,ω,v) ∈ D → ∀ c θ K b s, Realizes R ω v c θ K b s → ∀ x,
      a*T^2 ≤ Model.R (T,x)^6*‖s.scalar (T,x)‖/(K^4*ω^2) ∧
      exp (l*√T) ≤ Replica.left s x T^8*‖s.scalar (T,x)‖^3/(K^4*ω^8*T^8) := by
  have hy : ∀ p ∈ normalized '' D, Flux.Active p.2 := by
    rintro _ ⟨d,hd,rfl⟩
    exact (active ..).mpr (hv d hd).2.2.2
  obtain ⟨l,hl,a,ha,ht⟩ := Invariant.compact (hD.image_of_continuousOn (continuous hv)) hy
  refine ⟨a,ha,l,hl,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with T hT hp R ω v hd c θ K b s hs x
  obtain ⟨hR,hω,hn,he⟩ := hv (R,ω,v) hd
  change 0 < ω at hω
  obtain ⟨o,h₀,hc,hh⟩ := hs.history hR hω hn he
  have hm : (log ω, State.chart o o.a) ∈ normalized '' D := by
    rw [h₀,hc]
    exact ⟨_,hd,rfl⟩
  have hu := hT s o (log ω) c θ x hm hh.initial
  rw [hs.twist,exp_log hω,Invariant.reading] at hu
  have hk : 0 < K := hs.twist ▸ s.positive
  constructor <;> rw [le_div_iff₀ (by positivity)]
  · linarith only [hu.1]
  linarith only [hu.2]

end
end Tidal.Radial
