import Tidal.Disk.Diagonal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}
open Window
variable [FiniteDimensional ℂ X] {w : Window} (I : Segment w.times)

theorem Diagonal.flow (h : Diagonal w.times L) : Propagator w (transport I L) := by
  let D := ContinuousLinearMap.mul ℂ (ι → ℂ)
  constructor
  · apply D.continuous.comp_continuousOn
    rw [continuousOn_pi]
    intro i
    have hc := h.continuous_phase I i
    exact ((hc.comp (continuousOn_fst.prodMk continuousOn_snd.snd)
      (fun _ hp => ⟨hp.1,hp.2.2⟩)).sub
      (hc.comp continuousOn_snd (fun _ hp => hp.2))).cexp
  · intro t ht s hs x hx
    exact D.differentiableAt.comp x (differentiableAt_pi.mpr fun i =>
      ((h.differentiable_phase I i ht hx).sub (h.differentiable_phase I i hs hx)).cexp)
  · intro t ht s hs hts x hx
    refine (D.le_opNorm _).trans (mul_le_one₀ (ContinuousLinearMap.opNorm_mul_le _ _)
      (norm_nonneg _) ?_)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re]
    exact sub_nonpos.mpr (h.monotone I i ht hs hts hx)

namespace Evolution

variable (q : Evolution w X (ι → ℂ))

theorem continuous_force (hx : x ∈ w.disk I.a) :
    ContinuousOn (fun s => q.force q.solve I.a s x) w.times :=
  ((q.source q.small).slice _ I.first.1).joint.comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ hs => belong hs (nested (I.first.2 hs) hx))

theorem factor_eq (hP : q.P = Diagonal.transport I L)
    (ht : t ∈ w.times) (hx : x ∈ w.disk I.a) :
    q.solve t x = Diagonal.factor I L t x *
      ∫ s in w.future t, q.force q.solve I.a s x := by
  have hi := (q.source q.small).integral I.first.1 hx
  have hs : w.future t ⊆ w.future I.a := inter_subset_inter_right _ (Ioi_subset_Ioi (I.first.2 ht))
  rw [q.integral_eq ht (nested (I.first.2 ht) hx)]
  change _ = ContinuousLinearMap.mul ℂ (ι → ℂ) (Diagonal.factor I L t x) _
  rw [← ContinuousLinearMap.integral_comp_comm _ (hi.mono_set hs)]
  refine setIntegral_congr_fun (w.measurable t) ?_
  intro s _
  simp only [force,hP,ContinuousLinearMap.mul_apply',mul_neg]
  rw [Diagonal.factorization I L t s]

theorem derivative (h : Diagonal w.times L) (hP : q.P = Diagonal.transport I L)
    (ht : t ∈ w.times) (hx : x ∈ w.disk I.a) :
    HasDerivWithinAt (fun r => q.solve r x)
      (L t x * q.solve t x + q.rhs q.solve t x) w.times t := by
  have hd := (h.derivative I ht (unit_ball hx)).mul
    (I.tail_deriv (q.continuous_force I hx) ((q.source q.small).integral I.first.1 hx) ht)
  have he := q.factor_eq I hP ht hx
  have hf := hd.congr (f₁ := fun r => q.solve r x) (fun r hr => q.factor_eq I hP hr hx) he
  have hcancel : Diagonal.factor I L t x * -q.force q.solve I.a t x =
      q.rhs q.solve t x := by
    rw [force, hP, neg_neg, Diagonal.cancels]
  rw [hcancel, mul_comm (Diagonal.factor I L t x) (L t x), mul_assoc] at hf
  rw [he]
  exact hf

end Evolution

end
end Tidal.Disk
