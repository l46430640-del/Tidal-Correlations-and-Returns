import Tidal.Ranging.Signal
import Tidal.Ranging.Point

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

namespace Point
open Letter.Tilt Sharp
variable {p : Point C δ} {w : ℕ → Point C δ} {σ : ℕ → ℂ}

def budget (s : Scale ℕ) (w : ℕ → Point C δ) (i : ℕ) := 2*(w i).floor-4*s.height i

def value (p : Point C δ) := S p.pose

theorem locate (ht : Tendsto (date ∘ w) atTop atTop) (hs : ScaleAt s (date ∘ w)) (hd : 0 < δ) :
    (∀ᶠ i in s.u, |(w i).a.o.s (w i).t| ≤ s.height i ∧
      s.height i ≤ budget s w i ∧ |(w i).shape| ≤ exp (s.height i)) ∧
    ∀ {μ : ℕ → ℝ} {σ : ℕ → ℂ}, (∀ᶠ i in s.u, s.height i ≤ μ i ∧ μ i ≤ budget s w i) →
      CFast s μ (fun i => σ i-(w i).value) →
      (∀ᶠ i in s.u, σ i ≠ 0 ∧ (w i).value ≠ 0) ∧
        Fast s μ (fun i => spread (σ i)-(w i).shape) := by
  have e := epoch ht hs
  have hw : ∀ᶠ i in s.u, Window (originAt w i) (number w i) (time w i) C :=
    .of_forall fun i => (w i).window
  obtain ⟨X,m⟩ := e.base
  obtain ⟨h,z,n,D,p,M⟩ := central_window e m hw (angle w)
  have hz := p.from_zone (.of_forall fun i => (w i).centered)
  have hb := p.brief hd (.of_forall fun i => (w i).clear) hz one_pos
  simp only [one_mul] at hb
  constructor
  · filter_upwards [hb,reserve ht hs,s.top.eventually (eventually_ge_atTop 0),
      (m.shadow e).finite 1 one_pos] with i hi hh hp he
    rw [one_mul] at he
    exact ⟨hi,by unfold budget; linarith only [hh,hp],he⟩
  intro μ σ hμ hy
  apply Ranging.scalar e p hw M hz (.of_forall fun i => (w i).positive)
    (hμ.mono fun _ hi => hi.1) _ hy
  filter_upwards [hμ,hb] with i hi hh
  refine hi.2.trans ?_
  change 2*(w i).floor-4*s.height i ≤
    2*((w i).floor-|(originAt w i).o.s (time w i)|-s.height i)
  linarith only [hh]

end Point

end
end Tidal.Ranging
