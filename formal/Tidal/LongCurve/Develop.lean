import Tidal.LongCurve.Periodic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}
open Regularity
namespace Family
variable (q : Family P E d m g v Y)
include q

theorem variation (hd : 0 < d) (hm : 2 ≤ m) (hx : x₀ ∈ Ioo d (P-d)) :
    HasDerivAt (fun ε => deriv (fun x => (Y ε).q (E,x)) x₀)
      (exp (-g.f (E,0))*momentum g E) 0 := by
  apply (slope hd hx hm g E v).congr_of_eventuallyEq
  refine Eventually.of_forall fun ε => ?_
  have hi : x₀ ∈ Ico 0 P := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ((q.solutions ε).valid E x₀).exact.trans ((q.trace ε _ hi).field .F).self_of_nhds

theorem approaches (hg : Branch P g) (hp : 0 < P) (hm : 2 ≤ m) (A : ℝ) :
    Approaches (𝓝 0) A (fun ε => full (Y ε)) (full g) := by
  have ht := (smooth m g E v).continuousAt.tendsto
  rw [at_zero hm] at ht
  have hh : Approaches (𝓝 0) E (fun ε => full (Y ε)) (full g) := by
    intro k r hr
    filter_upwards [approach hg ht hr k d] with ε he
    apply local_close hp hg.toSolution (q.solutions ε)
    intro x hx i j hj
    rw [((trace_germ (q.trace ε x hx) (q.solutions ε) i).sub
      (Filter.EventuallyEq.refl _ (Regularity.trace (full g) E i))).iteratedDeriv_eq]
    exact he x hx _ _ hj
  intro k r hr
  exact (hh.strip hp (sol hg.toSolution) (Eventually.of_forall fun ε => sol (q.solutions ε))
    |A-E| k hr).mono fun _ he => he A le_rfl

theorem installed (hg : Branch P g) (hd : 0 < d) (hw : Radial o κ F ε L W)
    (hs : clock o κ o.a = E) (h₀ : o.a = 0) (h₁ : o.s 0 = 0)
    (h : input m g E v ε = data o (exp κ) ε)
    (hu : F = Insertion.shift g o (exp κ) ε (Insertion.scale g E (input m g E v ε))) :
    Installed P E d g (act (Insertion.scale g E (input m g E v ε)) W) (Y ε) := by
  refine ⟨q.solutions ε,fun x hx => ?_,fun x hx hy =>
    (q.trace ε x hx).trans (rim hg hd hy _ E)⟩
  have hi : x ∈ Ico 0 P := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply agree (law hw.toSolution _) (q.solutions ε)
  apply Collar.Piece.Germ.symm
  apply (q.trace ε x hi).trans
  have hc := hw.slices o.a le_rfl
  rw [hs,h₀,hu] at hc
  rw [coated,hc,h]
  exact (isOpen_Ioo.eventually_mem hx).mono fun _ hy =>
    Insertion.interior hd hy (exp_pos κ).ne' h₀ h₁ g ε E

end Family

end
end Tidal.LongCurve
