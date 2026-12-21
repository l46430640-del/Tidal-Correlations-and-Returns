import Tidal.Universal.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

open Turn Reduced Landing

/-- The bound on phase area is locally uniform at every active radial datum,
even if that datum itself has no generic return records. -/
theorem dense (hg : Radial o κ c θ P G) (ht : o.a ≤ t) :
    ∃ X C, (∀ n, Capped P (clock o κ t) (X n) C) ∧
      Prescription.Asymptotic (clock o κ t) X G := by
  let v : Flux.Screen := ![o.s t,o.p t,o.n t,log (o.φ t)]
  obtain ⟨w,R,hw,hT,hs⟩ := Prescription.dense (o.T t) v (o.npos ht)
  have he : Generic.initial (o.T t) v = State.chart o t := rfl
  rw [he] at hs
  have h₀ (n) := (hw n).zero
  obtain ⟨C,hC⟩ := local_bound (w := w) ht (by simp_rw [h₀]; exact hs) κ c
  choose X hX using fun n => Reduced.radial hg.freq (w n) c θ
  have ha (n) : clock (w n) κ 0 = clock o κ t := by rw [clock,hT,clock]
  refine ⟨X,C,fun n => ⟨w n,κ,c,θ,R n,hX n,hw n,by rw [h₀,ha],hC n⟩,
    Regularity.parameter (Prescription.smooth κ c θ) hs (period_pos hg.freq)
      (fun n => sol (hX n).toSolution) (sol hg.toSolution) (fun n x => ?_)
      (Prescription.identify hg ht)⟩
  rw [← ha n,Prescription.identify (hX n) (h₀ n).le]

end
end Tidal.Universal
