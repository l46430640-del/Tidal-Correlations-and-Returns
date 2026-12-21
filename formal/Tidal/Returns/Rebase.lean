import Tidal.Returns.Earlier
import Tidal.Reduced.Radial
import Tidal.Stability.Both

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Quadrature Landing
variable {w : Orbit} {g G : World} {d : Collar.Piece}

theorem same (hp : 0 < P) (hg : Through P A d g) (hG : Through P A d G) : g = G := by
  have he := Stability.unique hp (Reduced.sol hG.toSolution) (Reduced.sol hg.toSolution)
    (A := A) fun x => (Reduced.through hg x).trans (Reduced.through hG x).symm
  have hv (p : Weaver.Point) := (Reduced.join_eq ..).mp (congrFun he p)
  have h₁ : g.v = G.v := funext fun p => (hv p).1
  have h₂ : g.f = G.f := funext fun p => (hv p).2.1
  have h₃ : g.q = G.q := funext fun p => (hv p).2.2
  cases g; cases G
  simp only at h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem data (ht : o.a ≤ t) (hu : w.a ≤ u) (hc : chart w u = chart o t) (κ c θ : ℝ) :
    clock w κ u = clock o κ t ∧
    Collar.base w (exp κ) c u θ = Collar.base o (exp κ) c t θ := by
  have hs : w.s u = o.s t := congrFun hc 1
  have hp : w.p u = o.p t := congrFun hc 2
  have hn : w.n u = o.n t := (Flux.chart_n hu).symm.trans
    ((congrArg n hc).trans (Flux.chart_n ht))
  have hh : w.h u = o.h t := (Flux.chart_h hu).symm.trans
    ((congrArg h hc).trans (Flux.chart_h ht))
  have hf : log (w.φ u) = log (o.φ t) := congrFun hc 4
  exact ⟨congrArg (· + κ) (congrFun hc 0),by
    simp only [Collar.base,original,twist,potential,hs,hp,hn,hh,hf]⟩

/-- Any slice with radial Cauchy data fixes the solution on the whole
area axis, including slices of arbitrarily large orbit area. -/
theorem rebase (hp : exp κ*P = 2*π) (ht : o.a ≤ t)
    (hg : Through P (clock o κ t) (Collar.base o (exp κ) c t θ) g)
    (hb : B ≤ clock o κ t) :
    ∃ w : Orbit, w.a = 0 ∧ clock w κ w.a = B ∧ Reduced.Radial w κ c θ P g := by
  have ha : Flux.Active (chart o t) := by
    rw [Flux.Active,j,show R (chart o t) = o.R t from o.area_eq ht]
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have hB : B-κ ≤ chart o t 0 := sub_le_iff_le_add.mpr hb
  obtain ⟨w,hw,hv,u,hu,he⟩ := origin hB ha
  obtain ⟨G,hG⟩ := Reduced.radial hp w c θ
  obtain ⟨hc,hd⟩ := data ht (hw.le.trans hu) he κ c θ
  have h := hG.through (hw.le.trans hu)
  rw [hc,hd] at h
  exact ⟨w,hw,by rw [hw,clock,hv,sub_add_cancel],(same (Reduced.period_pos hp) hg h).symm ▸ hG⟩

end
end Tidal.Returns
