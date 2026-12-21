import Tidal.Pilot.System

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

def jump (P : ℝ) (i : ℤ) := pair (i • P) 0
def Deck (P : ℝ) (α : Plane → Plane) :=
  ∀ (x : Plane) (i : ℤ), α (x+jump P i) = α x+jump P i

@[simp] theorem jump_zero (P : ℝ) (i : ℤ) : jump P i 0 = i • P := rfl
@[simp] theorem jump_one (P : ℝ) (i : ℤ) : jump P i 1 = 0 := rfl

theorem Deck.comp (hα : Deck P α) (hβ : Deck P β) : Deck P (α ∘ β) :=
  fun x i => (congrArg α (hβ x i)).trans (hα (β x) i)

theorem Form.period (hv : Valid P h) (t : ℝ) (p : Plane) (i : ℤ) :
    h.drive t (p+jump P i) = h.drive t p := by
  have he {F : Scalar} (hf : Smooth P F) : F (t,p 0+i • P) = F (t,p 0) :=
    (hf.loop t).zsmul i _
  simp only [drive,angle,force,Form.slope,ham,square,Pi.add_apply,jump_zero,jump_one,add_zero,
    he hv.speed,he hv.l,he hv.m,he hv.k,he hv.push,he (Pilot.slope hv.l),he (Pilot.slope hv.m),
    he (Pilot.slope hv.k),he (Pilot.slope hv.speed)]

theorem Flight.shift (hd : Flight h γ t) (hv : Valid P h) (i : ℤ) :
    Flight h (fun u => γ u+jump P i) t := by
  unfold Flight
  rw [period hv]
  exact hd.add_const _

theorem System.deck (d : System P) (ht : A ≤ t) : Deck P (d.launch A t) := by
  intro x i
  simpa only [d.launch_start] using d.unique ht (γ := fun u => d.launch A u x+jump P i)
    (fun _ hu => (d.flight hu.1 x).shift d.valid i)

def translate (f : ℝ → ℝ) (x : Plane) := pair (x 0) (x 1-f (x 0))

theorem translate_deck (hf : Function.Periodic f P) : Deck P (translate f) := by
  intro x i
  funext j
  fin_cases j <;> simp [translate,pair]
  simpa using hf.zsmul i (x 0)

theorem translation (hf : Measurable f) : MeasurePreserving (translate f) volume volume := by
  have he := MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure ℝ))
    (g := fun x y : ℝ => y-f x) (measurable_snd.sub (hf.comp measurable_fst))
    (ae_of_all _ fun x => by
      simpa [sub_eq_add_neg] using (measurePreserving_add_right volume (-f x)).map_eq)
  have hp := volume_preserving_finTwoArrow ℝ
  exact (hp.symm MeasurableEquiv.finTwoArrow).comp (he.comp hp)

end
end Tidal.Pilot
