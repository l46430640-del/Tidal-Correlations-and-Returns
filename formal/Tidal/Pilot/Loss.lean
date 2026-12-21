import Tidal.Pilot.Cylinder

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
open Form
variable {ι : Type} {S : Set Plane} {J : Set ℝ} {d : System P} {α β : Plane → Plane}

def lands (P : ℝ) (J : Set ℝ) (x : ℝ) := ∃ i : ℤ, x+i • P ∈ J

def miss (P : ℝ) (J : Set ℝ) (α : Plane → Plane) (S : Set Plane) :=
  {x | x ∈ cell P 0 ∧ x ∈ S ∧ lands P J (α x 0)}

theorem Lift.missed (h : Lift P α) (hp : 0 < P)
    (hB : ∀ p ∈ miss P J α S, |α p 1| ≤ B) :
    volume (miss P J α S) ≤ volume J * ENNReal.ofReal (2*B) := by
  apply le_trans _ (h.loss hp J B)
  apply measure_mono
  intro p he
  obtain ⟨i,hi⟩ := he.2.2
  refine ⟨he.1,i,hi,?_⟩
  simpa using hB p he

/-- Pieces of one cylinder may be tested at different final times. -/
theorem losses [Fintype ι] (hp : 0 < P) {F : ι → Plane → Plane} {D : ι → Set Plane}
    {K : ι → Set ℝ} (h : ∀ i, Lift P (F i))
    (hB : ∀ i, ∀ p ∈ miss P (K i) (F i) (D i), |F i p 1| ≤ B) :
    volume (⋃ i, miss P (K i) (F i) (D i)) ≤
      (∑ i, volume (K i)) * ENNReal.ofReal (2*B) := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (h i).missed hp (hB i)

def departure (d : System P) (A t : ℝ) (f : ℝ → ℝ) := d.launch A t ∘ translate f

theorem depart (d : System P) (ht : A ≤ t) (hf : Measurable f) (hl : Function.Periodic f P) :
    Lift P (departure d A t f) :=
  (d.lift ht).comp (translate_lift hf hl)

end
end Tidal.Pilot
