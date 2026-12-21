import Tidal.Returns.Measured

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
open Landing (clock)
variable {t u B β q : ℝ} {f : ℝ → State}

def bound (f : ℝ → State) (β A B : ℝ) :=
  (1-β+β*exp (-2*(B-A)))*amplitudeSq (f B)

theorem prices (hg : Reduced.Radial o κ c θ s.P s.g) (ht : o.a ≤ t) (hu : o.a ≤ u) (β : ℝ) :
    bound (state s κ θ) β (clock o κ t) (clock o κ u) =
      (1-β+β*(o.R u/o.R t)^2)*o.amp u := by
  rw [bound,along hg hu,chart_amp hu,← o.area_eq ht,← o.area_eq hu,← exp_sub,← exp_nat_mul]
  rw [show -2*(clock o κ u-clock o κ t) = (2:ℕ)*(-o.T u - -o.T t) by
    unfold clock
    push_cast
    ring]

theorem Initial.measured (h : Initial s o κ c θ) (hq : Kinetic.Critical q)
    (hz : state s κ θ A 1 = 0) (hu : A ≤ B) :
    let f := state s κ θ
    q^2*total f A B ≤ kinetic f A B ∧ amplitudeSq (f A) ≤ bound f (q^2) A B := by
  obtain ⟨w,_,hA,hg⟩ := h.entire A
  let r := Returns.base w κ c θ
  let t := r.time A
  let u := r.time B
  have ht : w.a ≤ t := r.time_mem _
  have hv : w.a ≤ u := r.time_mem _
  have ha : r.clock t = A := Reference.right hA
  have hb : r.clock u = B := Reference.right (hA.trans hu)
  have hi : t ≤ u := by
    by_contra! hr
    exact hu.not_gt (hb ▸ ha ▸ r.order hv ht hr)
  change clock w κ t = A at ha
  change clock w κ u = B at hb
  rw [← ha,along hg ht] at hz
  rw [← ha,← hb]
  dsimp only
  rw [prices hg ht hv,along hg ht,chart_amp ht,← sub_nonneg,
    integral hg (Evolves.smooth h.deriv).continuous ht hi]
  exact ⟨hq.share ht hz hi,hq.growth ht hz hi⟩

end
end Tidal.Returns
