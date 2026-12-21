import Tidal.Disk.Reality

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}
open Window

/-- Preservation of any real parameter slice containing the spatial direction. -/
structure RealData (S : Set ℝ) (R : Submodule ℝ X) (e : X) (L : ℝ → X → ι → ℂ)
    (A : ℝ → X → (ι → ℂ) → ι → ℂ)
    (B : ℝ → X → (ι → ℂ) → (ι → ℂ) →L[ℂ] (ι → ℂ)) : Prop where
  axis : e ∈ R
  diag : ∀ t ∈ S, ∀ x ∈ ball 0 1, x ∈ R → IsReal (L t x)
  free : ∀ t ∈ S, ∀ x ∈ ball 0 1, x ∈ R → ∀ u, ‖u‖ < 1 → IsReal u → IsReal (A t x u)
  linear : ∀ t ∈ S, ∀ x ∈ ball 0 1, x ∈ R → ∀ u, ‖u‖ < 1 → IsReal u →
    ∀ v, IsReal v → IsReal (B t x u v)

variable {R : Submodule ℝ X} {w : Window} (I : Segment w.times)

omit [Fintype ι] in
theorem Diagonal.phase_real (h : Diagonal w.times L) (ht : t ∈ w.times)
    (hx : x ∈ ball 0 1) (hr : ∀ r ∈ w.times, IsReal (L r x)) :
    IsReal (phase I L t x) := by
  intro i
  have hm := I.connected.uIcc_subset I.first.1 ht
  have hi := (h.time i hx).mono hm |>.intervalIntegrable (μ := volume)
  change Complex.imCLM (∫ s in I.a..t, L s x i) = 0
  rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
  rw [intervalIntegral.integral_congr (f := fun s => Complex.imCLM (L s x i))
    (g := fun _ => 0) (fun s hs => hr s (hm hs) i)]
  simp

theorem Diagonal.transport_real (h : Diagonal w.times L) (ht : t ∈ w.times) (hs : s ∈ w.times)
    (hx : x ∈ ball 0 1) (hr : ∀ r ∈ w.times, IsReal (L r x))
    {y : ι → ℂ} (hy : IsReal y) : IsReal (transport I L t s x y) :=
  ((h.phase_real I ht hx hr).sub (h.phase_real I hs hx hr)).exp.mul hy

namespace Evolution

variable [FiniteDimensional ℂ X]
  (q : Evolution w X (ι → ℂ)) (h : Diagonal w.times L) (hP : q.P = Diagonal.transport I L)
  (hr : RealData w.times R q.e L q.A q.B)

include h hP hr

theorem real_iterate (n : ℕ) (ht : t ∈ w.times) (hx : x ∈ w.disk t) (hrx : x ∈ R) :
    IsReal (iterate q.next n t x) := by
  induction n generalizing t x with
  | zero => exact IsReal.zero
  | succ n ih =>
    rw [Contraction.step]
    have hu := q.contraction.small n
    apply IsReal.integral ((q.source hu).integral ht hx)
    filter_upwards [ae_restrict_mem (w.measurable t)] with s hs
    have hx' := nested (mem_Ioi.mp hs.2).le hx
    have h1 := unit_ball hx
    have h2 := hu.unit hs.1 hx'
    have hy := ih hs.1 hx' hrx
    have hv := IsReal.direction hx' hrx hr.axis isOpen_ball
      (hu.1.diff s hs.1 _ hx') (fun _ hm ha => ih hs.1 hm ha)
    unfold force rhs
    rw [hP]
    exact (h.transport_real I ht hs.1 h1 (fun _ ha => hr.diag _ ha _ h1 hrx)
      ((hr.free _ hs.1 _ h1 hrx _ h2 hy).add
        (hr.linear _ hs.1 _ h1 hrx _ h2 hy _ hv))).neg

theorem real_solution (ht : t ∈ w.times) (hx : x ∈ w.disk t) (hrx : x ∈ R) :
    IsReal (q.solve t x) :=
  IsReal.closed.mem_of_tendsto (q.contraction.converges ht hx)
    (.of_forall fun n => q.real_iterate I h hP hr n ht hx hrx)

end Evolution

end
end Tidal.Disk
