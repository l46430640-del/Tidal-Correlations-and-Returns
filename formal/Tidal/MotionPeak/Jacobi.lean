import Tidal.MotionPeak.Summit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Axis

def killing (S : ℝ) : Axis → ℝ
  | X => S
  | _ => 0

theorem coframe (o : Orbit) (c t θ : ℝ) :
    values o c t θ ⟨0,1,0,0⟩ = killing (U o t θ) := by
  ext i
  cases i <;> simp [values,killing]

def project (b : Velocity) (J : Axis → ℝ) (i : Axis) :=
  J i + Frame.inner b.atAxis J * b.atAxis i

theorem projection (S : ℝ) {b : Velocity} (hb : b.unit) :
    let W := project b (killing S)
    Frame.inner b.atAxis W = 0 ∧ Frame.inner W W = S^2+(S*b.x)^2 := by
  simp only [project,Frame.inner,Velocity.atAxis,killing]
  constructor
  · linear_combination -(S*b.x)*hb.2
  linear_combination -(S*b.x)^2*hb.2

def separation (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  let W := project (u t) (killing (length o γ t))
  √(Frame.inner W W)

theorem distance (g : Geodesic o γ u) (ht : 0 ≤ t) :
    separation o γ u t = √(length o γ t^2+Particle.first o 0 (γ 0) (u 0)^2) := by
  rw [separation,(projection _ (g.unit _ ht)).2]
  exact congrArg (fun m => √(length o γ t^2+m^2))
    (Particle.constant (f := fun s => Particle.first o s (γ s) (u s)) ht
      (fun _ hs => g.kill₁ hs))

theorem compare (g : Geodesic o γ u) (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    separation o γ u t ≤ separation o γ u s ↔ length o γ t ≤ length o γ s := by
  have hp : 0 < length o γ t := U_pos ..
  have hq : 0 < length o γ s := U_pos ..
  rw [distance g ht,distance g hs,sqrt_le_sqrt_iff (by positivity),
    add_le_add_iff_right,sq_le_sq₀ hp.le hq.le]

theorem maxima (g : Geodesic o γ u) (ht : 0 < t) :
    IsLocalMax (separation o γ u) t ↔ IsLocalMax (length o γ) t :=
  eventually_congr ((eventually_gt_nhds ht).mono fun _ he => compare g he.le ht.le)

theorem minima (g : Geodesic o γ u) (ht : 0 < t) :
    IsLocalMin (separation o γ u) t ↔ IsLocalMin (length o γ) t :=
  eventually_congr ((eventually_gt_nhds ht).mono fun _ he => compare g ht.le he.le)

/-- Translations of the first coordinate give a variation through
geodesics, with the same proper time and unit tangent components. -/
theorem variation (g : Geodesic o γ u) (c x y : ℝ) :
    ∃ F : ℝ → ℝ → ℝ, ∃ G : ℝ → ℝ, G 0 = y ∧
    (∀ b, F b 0 = x+b) ∧
    (∀ t b, HasDerivAt (fun z => F z t) 1 b) ∧
    ∀ t ≥ 0, (∀ b, HasDerivAt (F b) (firstRate o c γ u t) t) ∧
      HasDerivAt G (secondRate o γ u t) t ∧ HasDerivAt γ (angleRate o γ u t) t ∧
      HasDerivAt (proper o γ u) (rate o γ u t) t := by
  obtain ⟨F,G,hx,hy,he⟩ := g.lift c x y
  exact ⟨fun b t => F t+b,G,hy,fun _ => congrArg (·+_) hx,
    fun t b => (hasDerivAt_id' b).const_add (F t),
    fun t ht => ⟨fun b => (he t ht).1.add_const b,(he t ht).2⟩⟩

end
end Tidal.MotionPeak
