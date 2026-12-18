import Tidal.Science.Isolation
import Tidal.Causal.Lift

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Selection Domain Tidal.Data
namespace Family
variable {δ d C σ l c x y ε : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)

/-- Exact size of the causal cone in the angular coordinate of the
quotient circle, including the actual lapse and the two orbit lifts. -/
def Travel (g : Weaver.Metric) (o : Orbit) (A x : ℝ) :=
  let R := Causal.radius o A
  Causal.horizon o A ≤ reach A ∧ Tendsto R atTop (𝓝 (Causal.horizon o A)) ∧
  IsLUB {d | ∃ T θ a b, Causal.Ray g T θ a b ∧ T a = A ∧ θ a = x ∧ d = |θ b-x|}
    (Causal.horizon o A) ∧
  ∀ B ≥ A, IsGreatest {d | ∃ θ, Causal.Ray g id θ A B ∧ θ A = x ∧ d = |θ B-x|} (R B) ∧
    ∀ y X Y, |y-x| ≤ R B ↔
      ∃ v, |v| ≤ 1 ∧ Causal.angle o A x v B = y ∧
        ∃ ξ η, ξ A = X ∧ η A = Y ∧ Causal.Lift g o A x v ξ η

private theorem travel {o : Orbit} {g : Weaver.Metric} {β A : ℝ}
    (w : Causal.Window g o C β (margin d) c) (ha : o.T o.a = A)
    (hs : Clear β (margin d) (A,x)) : Travel g o A x :=
  ⟨Causal.horizon_bound w.controlled ha.le,Causal.tends w.controlled ha.le,w.limit ha.le hs,
    fun _ h => ⟨w.sharp ha.le hs h,fun _ => w.attainable ha.le hs h⟩⟩

theorem window (ε : ℝ) : Causal.Window (p.world ε).g (p.f 0).o C 1 (margin d) c := by
  have ha : Launch (p.f 0) (datum u l) := p.experiment.base.1
  have ht := tail p.setup.family p.selection.base ha
  refine ⟨(p.world ε).regular,ht,by simp,(launch_budget ha).trans_lt p.setup.small,?_⟩
  exact fun _ hu _ hw => agreement (by simp : |(1:ℝ)| = 1) ha hu ht (p.world ε).evolves
    (fun _ hv => cover_left p.setup.arcs.buffer ha hv c ε) hw

theorem second_window (he : ε = 0 ∨ ε ∈ D) :
    Causal.Window (p.world ε).g (p.f ε).o C (-1) (margin d) c := by
  have hl := p.selection.all ε
  have ha := (p.train ε).1
  rw [show step D ε = ε by rcases he with rfl|h <;> simp [step, *]] at ha hl
  have ht := tail p.setup.family hl ha
  refine ⟨(p.world ε).regular,ht,by simp,(launch_budget ha).trans_lt p.setup.small,?_⟩
  exact fun _ hu _ hw => agreement (by simp : |(-1:ℝ)| = 1) ha hu ht (p.world ε).evolves
    (fun _ hv => cover_right p.setup.arcs.buffer ha hv c) hw

theorem reach_left (ε : ℝ) (hx : x ∈ Data.first d) :
    Travel (p.world ε).g (p.f 0).o (u 0) x := by
  have ha : Launch (p.f 0) (datum u l) := p.experiment.base.1
  have hs : Clear 1 (margin d) (u 0,x) := by
    simp only [Clear,one_mul]
    linarith [p.setup.arcs.upper hx,p.setup.small]
  exact travel (p.window ε) (launch_T ha) hs

theorem reach_right (he : ε = 0 ∨ ε ∈ D) (hy : y ∈ Data.second d) :
    Travel (p.world ε).g (p.f ε).o (u 0) y := by
  have hs : Clear (-1) (margin d) (u 0,y) := by
    simp only [Clear,neg_one_mul]
    linarith [p.setup.arcs.lower hy,p.setup.small]
  exact travel (p.second_window he) (launch_T (p.train ε).1) hs

end Family

end
end Tidal.Letter
