import Tidal.Leg.Small

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Leg
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X} {i : Bool}
  {y u : α × ℝ → X → State}
variable {v h : α × ℝ → X → State} {k : α × ℝ → X → ℂ} {σ : α → ℂ}
variable {η : α → X → State} {b : α → ℝ}

def liftData (η : α → X → State) (z : α × ℝ) := η z.1

def source (i : Bool) (σ : α → ℂ) (k : α × ℝ → X → ℂ)
    (y v : α × ℝ → X → State) (e : X) (η : α → X → State) (z : α × ℝ)
    (x : X × State) (w : State) :=
  du i (σ z.1) z.2 (k z x.1) (y z x.1) (v z x.1) (x.2 + η z.1 x.1)
    (w + jet e (liftData η) z x.1)

theorem source_affine (z : (α × ℝ) × X × State) :
    LinearJet (source i σ k y v e η z.1 z.2) :=
  affine i (σ z.1.1) z.1.2 (k z.1 z.2.1) (y z.1 z.2.1) (v z.1 z.2.1)
    (z.2.2 + η z.1.1 z.2.1) (jet e (liftData η) z.1 z.2.1)

theorem datum_add {j : Option Slot} (he : e ∈ R)
    [FiniteDimensional ℂ X] (hη : ∀ j, Datum B.base R (fun a x => η a x j)) (a : Slot) :
    Mild B (R.prod (realVec Slot)) (fun z x =>
      (probe j + jet e (liftData η) z x.1) a) := by
  simp only [Pi.add_apply, jet, liftData]
  exact (Mild.const (probe_real j a)).add (((hη a).spatial he).mild (B := B)).first

theorem datum_coord (hη : ∀ j, Datum B.base R (fun a x => η a x j)) (jj : Slot) :
    Mild B (R.prod (realVec Slot)) (fun z x => (x.2 + η z.1 x.1) jj) := by
  simp only [Pi.add_apply]
  exact (Mild.coord (R := R) (B := B) jj).add ((hη jj).mild (B := B)).first

theorem Frame.probe_bound [FiniteDimensional ℂ X] (q : Frame B R σ y v k)
    (he : e ∈ R) (hη : ∀ j, Datum B.base R (fun a x => η a x j)) (i : Bool) :
    ∀ j a, Fast B (R.prod (realVec Slot))
      (fun z x => source i σ k y v e η z x (probe j) a) := by
  intro j a
  have ha := datum_coord (B := B) (R := R) (η := η) hη
  have hb := datum_add (B := B) (R := R) (e := e) (η := η) (j := j) he hη
  have hc := q.first.forcing (u := fun z x => x.2 + η z.1 x.1)
    (h := fun z x => probe j + jet e (liftData η) z x.1)
  exact hc ha hb i a

theorem Frame.system [FiniteDimensional ℂ X] (q : Frame B R σ y v k)
    (he : e ∈ R) (hη : ∀ j, Datum B.base R (fun a x => η a x j)) (i : Bool) :
    System B R (fun _ _ => 0) (source i σ k y v e η) := by
  refine ⟨?_,?_,.of_forall source_affine,q.probe_bound he hη i⟩
  · intro j
    exact Regular.const (c := 0) rfl
  · intro j
    exact .of_forall fun _ => show (0:ℝ) ≤ (0:ℂ).re from le_rfl

structure Correction (B : Band α) (R : Submodule ℝ X) (e : X) (i : Bool)
    (σ : α → ℂ) (k : α × ℝ → X → ℂ) (y v u : α × ℝ → X → State) : Prop where
  frame : Frame B R σ y v k
  mild : ∀ j, Mild B R (fun z x => u z x j)
  time : ∀ j, Time B (fun z x => u z x j) (fun z x =>
    du i (σ z.1) z.2 (k z x) (y z x) (v z x) (u z x) (jet e u z x) j)

theorem Frame.solve [FiniteDimensional ℂ X] (q : Frame B R σ y v k)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) (hη : ∀ j, Datum B.base R (fun a x => η a x j))
    (hb : ∀ᶠ a in B.base.l, IsGreatest (B.times a) (b a)) (i : Bool) :
    ∃ u, Correction B R e i σ k y v u ∧
      ∀ᶠ z in (B.base.space X).l, u (z.1,b z.1) z.2 = η z.1 z.2 := by
  obtain ⟨w,hw⟩ := (q.system he hη i).solve hen he
  let u := fun (z : α × ℝ) (x : X) => w z x + η z.1 x
  have hu (j : Slot) : Mild B R (fun z x => u z x j) :=
    (hw.fast j).mild.add (hη j).mild
  have hx : ∀ᶠ z in (B.space X).l,
      jet e u z.1 z.2 = jet e w z.1 z.2 + jet e (liftData η) z.1 z.2 := by
    refine (eventually_all.mpr fun j => ?_).mono fun _ hi => funext hi
    exact Space.value (((hw.fast j).1.space e).add (datum_space (hη j) e)) (hu j).1
  refine ⟨u,⟨q,hu,?_⟩,?_⟩
  · intro j
    apply ((hw.component j).add (Time.static (fun a x => η a x j))).eq
    filter_upwards [hx] with z hz
    rw [hz]
    simp only [Pi.zero_apply,zero_mul,zero_add,add_zero]
    rfl
  · have ho := (Band.at_time (B := B) (a := b) (hb.mono fun _ h => h.1)).space X
    filter_upwards [ho.tends.eventually hw.terminal,Scale.lift X hb] with z hz h
    change w (z.1,b z.1) z.2 + η z.1 z.2 = η z.1 z.2
    exact (congrArg (· + η z.1 z.2) (hz h)).trans (zero_add _)

end
end Tidal.Leg
