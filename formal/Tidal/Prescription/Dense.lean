import Tidal.Prescription.Chart
import Tidal.Prescription.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Landing Turn
open scoped ContDiff ENat
variable {o : Orbit} {κ c θ P A t : ℝ} {g : World} {X : ℕ → World}
open Flux (Screen)

theorem dense (T : ℝ) (v : Screen) (hv : 0 < v 2) :
    ∃ (w : ℕ → Orbit) (C : ℕ → ℝ),
      (∀ n, Generic.Survey (w n) (C n)) ∧ (∀ n, (w n).T 0 = T) ∧
      Tendsto (fun n => State.chart (w n) 0) atTop (𝓝 (Generic.initial T v)) := by
  have hd := Measure.dense_of_ae (Generic.radial T)
  have ho : IsOpen {v : Screen | 0 < v 2} := isOpen_lt continuous_const (continuous_apply 2)
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (ho.inter_closure ⟨hv,hd v⟩)
  have he (n : ℕ) : ∃ o : Orbit, ∃ C : ℝ, Generic.Survey o C ∧ State.chart o 0 =
      Generic.initial T (s n) := by
    obtain ⟨⟨o,ha,h₀⟩,C,_,hh⟩ := (hs n).2 (hs n).1
    exact ⟨o,C,hh o ha h₀,h₀⟩
  choose w C h he using he
  refine ⟨w,C,h,fun n => congrFun (he n) 0,?_⟩
  simp_rw [he]
  apply ContinuousAt.tendsto _ |>.comp ht
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_const
  · exact (continuous_apply 0).continuousAt
  · exact (continuous_apply 1).continuousAt
  · exact (continuous_apply 2).continuousAt.log hv.ne'
  · exact (continuous_apply 3).continuousAt

theorem approximate (hg : Radial o κ c θ P g) (ht : o.a ≤ t) :
    ∃ X, (∀ n, Regular P (clock o κ t) (X n)) ∧ Asymptotic (clock o κ t) X g := by
  let v : Screen := ![o.s t,o.p t,o.n t,log (o.φ t)]
  obtain ⟨w,C,hw,hT,hs⟩ := dense (o.T t) v (o.npos ht)
  have he : Generic.initial (o.T t) v = State.chart o t := rfl
  rw [he] at hs
  choose X hX using fun n => Reduced.radial hg.freq (w n) c θ
  have ha (n) : clock (w n) κ 0 = clock o κ t := by rw [clock,hT,clock]
  refine ⟨X,fun n => ⟨w n,κ,c,θ,C n,hX n,hw n,by rw [(hw n).zero,ha]⟩,
    Regularity.parameter (smooth κ c θ) hs (period_pos hg.freq)
      (fun n => sol (hX n).toSolution) (sol hg.toSolution) (fun n x => ?_) (identify hg ht)⟩
  rw [← ha n,identify (hX n) (hw n).zero.le]

end
end Tidal.Prescription
