import Tidal.Returns.Data

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Radial
noncomputable section
open scoped NNReal

open Real Turn Geometry Quadrature
variable {R ω c θ K A T x C : ℝ} {v : Flux.Screen}
  {b : Marked.Base} {s f : Model} {o : Orbit}

/-- The four parameters are s, p, n and log φ. R is the area on the
marked slice and ω the positive spatial frequency. -/
def record (R ω : ℝ) (v : Flux.Screen) (c θ : ℝ) : Collar.Piece :=
  let H := v 2 + ((v 1)^2+(ω*R*sinh (v 0))^2+exp (v 3))/(4*v 2)
  ⟨Takeoff.circle ω (v 0) (v 1) (v 2) θ, fun _ => v 3/2-log (v 2),
    fun x => c+(2*H-v 1*cos (θ+ω*x))/ω⟩

structure Realizes (R ω : ℝ) (v : Flux.Screen) (c θ K : ℝ) (b : Marked.Base)
    (s : Model) : Prop where
  area : Model.R (s.A,0) = R
  period : ω*s.P = 2*π
  twist : s.K = K
  connection : s.b = b
  values : s.g.record s.A = record R ω v c θ

def chart (R ω : ℝ) (v : Flux.Screen) := Generic.initial (-log R-log ω) v

theorem chart_record (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2) (c θ : ℝ) :
    Returns.record (chart R ω v) (log ω) c θ = record R ω v c θ := by
  have hr : State.R (chart R ω v) = ω*R := by
    change exp (-(-log R-log ω)) = _
    rw [neg_sub,sub_neg_eq_add,exp_add,exp_log hω,exp_log hR]
  have hd : State.n (chart R ω v) = v 2 := exp_log hn
  simp only [Returns.record,State.h,State.j,hr,hd,exp_log hω]
  rfl

theorem realizes_iff (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2) :
    Realizes R ω v c θ K b s ↔ Returns.Given (chart R ω v) (log ω) c θ K b s := by
  have ht : (chart R ω v) 0+log ω = -log R := sub_add_cancel ..
  constructor
  · intro h
    refine ⟨by rw [exp_log hω,h.period],?_,h.twist,h.connection,?_⟩
    · rw [ht,← h.area,Model.R,log_exp,neg_neg]
    rw [chart_record hR hω hn,h.values]
  intro h
  refine ⟨?_,?_,h.twist,h.connection,?_⟩
  · rw [Model.R,h.time,ht]
    exact (congrArg exp (neg_neg (log R))).trans (exp_log hR)
  · rw [← exp_log hω,h.period]
  rw [h.values,chart_record hR hω hn]

theorem active (R ω : ℝ) (v : Flux.Screen) :
    Flux.Active (chart R ω v) ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := Returns.active_iff _

theorem wellposed (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2)
    (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) (hK : 0 < K) (hb : Regularity.Start (2*π/ω) b)
    (c θ : ℝ) : ∃! s, Realizes R ω v c θ K b s := by
  have hp : exp (log ω)*(2*π/ω) = 2*π := by rw [exp_log hω,mul_div_cancel₀ _ hω.ne']
  simp_rw [realizes_iff hR hω hn]
  exact Returns.solve ((active R ω v).2 ha) hp hK hb c θ

end
end Tidal.Radial
