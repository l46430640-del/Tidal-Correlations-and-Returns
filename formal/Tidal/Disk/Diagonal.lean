import Tidal.Disk.Primitive
import Tidal.Disk.Contract

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}

structure Diagonal (S : Set ℝ) (L : ℝ → X → ι → ℂ) : Prop where
  joint : ∀ i, ContinuousOn (fun p : ℝ × X => L p.1 p.2 i) (S ×ˢ ball 0 1)
  diff : ∀ i, ∀ t ∈ S, ∀ x ∈ ball 0 1, DifferentiableAt ℂ (fun y => L t y i) x
  sign : ∀ i, ∀ t ∈ S, ∀ x ∈ ball 0 1, 0 ≤ (L t x i).re

namespace Diagonal

def phase (I : Segment S) (L : ℝ → X → ι → ℂ) (t : ℝ) (x : X) (i : ι) :=
  primitive I (fun r y => L r y i) t x

def factor (I : Segment S) (L : ℝ → X → ι → ℂ) (t : ℝ) (x : X) (i : ι) :=
  Complex.exp (phase I L t x i)

def transport (I : Segment S) (L : ℝ → X → ι → ℂ) (t s : ℝ) (x : X) :=
  ContinuousLinearMap.mul ℂ (ι → ℂ)
    (fun i => Complex.exp (phase I L t x i - phase I L s x i))

variable (I : Segment S) (h : Diagonal S L)

omit [Fintype ι] [NormedSpace ℂ X] [NormedAddCommGroup X] in
theorem phase_start (L : ℝ → X → ι → ℂ) (x : X) (i : ι) :
    phase I L I.a x i = 0 := by simp [phase,primitive]

omit [NormedSpace ℂ X] [NormedAddCommGroup X] in
theorem factorization (L : ℝ → X → ι → ℂ) (t s : ℝ) (x : X) (y : ι → ℂ) :
    transport I L t s x y = factor I L t x * transport I L I.a s x y := by
  ext i
  simp only [transport,ContinuousLinearMap.mul_apply',Pi.mul_apply,phase_start,zero_add,
    factor,← mul_assoc,← Complex.exp_add, sub_eq_add_neg]

omit [NormedSpace ℂ X] [NormedAddCommGroup X] in
theorem cancels (L : ℝ → X → ι → ℂ) (t : ℝ) (x : X) (y : ι → ℂ) :
    factor I L t x * transport I L I.a t x y = y := by
  rw [← factorization]
  ext i
  simp [transport, ContinuousLinearMap.mul_apply']

include h
omit [Fintype ι] in
theorem time (i : ι) (hx : x ∈ ball 0 1) :
    ContinuousOn (fun t => L t x i) S :=
  (h.joint i).comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,hx⟩

omit [Fintype ι] in
theorem continuous_phase (i : ι) :
    ContinuousOn (fun p : ℝ × X => phase I L p.1 p.2 i) (S ×ˢ ball 0 1) :=
  primitive_joint I (f := fun t y => L t y i) (h.joint i)

omit [Fintype ι] in
theorem monotone (i : ι) (ht : t ∈ S) (hs : s ∈ S) (hts : t ≤ s)
    (hx : x ∈ ball 0 1) : (phase I L t x i).re ≤ (phase I L s x i).re := by
  have hi {r u : ℝ} (hr : r ∈ S) (hu : u ∈ S) :
      IntervalIntegrable (fun t => L t x i) volume r u :=
    ((h.time i hx).mono (I.connected.uIcc_subset hr hu)).intervalIntegrable
  have h0 : 0 ≤ Complex.reCLM (∫ r in t..s, L r x i) := by
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hi ht hs)]
    exact intervalIntegral.integral_nonneg hts (fun r hr =>
      h.sign i r (I.connected.out ht hs hr) x hx)
  unfold phase primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi I.first.1 ht) (hi ht hs),
    Complex.add_re]
  exact le_add_of_nonneg_right h0

omit [Fintype ι] in
theorem derivative (ht : t ∈ S) (hx : x ∈ ball 0 1) :
    HasDerivWithinAt (fun r => factor I L r x) (factor I L t x * L t x) S t :=
  hasDerivWithinAt_pi.mpr fun i => (I.deriv (h.time i hx) ht).cexp

variable [FiniteDimensional ℂ X]

omit [Fintype ι] in
theorem differentiable_phase (i : ι) (ht : t ∈ S) (hx : x ∈ ball 0 1) :
    DifferentiableAt ℂ (fun y => phase I L t y i) x :=
  holo_integral (f := fun t y => L t y i) I.closed isOpen_ball (I.first.2 ht)
    (I.connected.out I.first.1 ht) (h.joint i) (h.diff i) hx

end Diagonal

end
end Tidal.Disk
