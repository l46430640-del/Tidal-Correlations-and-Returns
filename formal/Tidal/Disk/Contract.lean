import Tidal.Disk.Evolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
open Window

namespace Evolution
variable {w : Window} (q : Evolution w X E)
  {u v : ℝ → X → E} {t s M : ℝ} {x : X}

theorem change (hu : Small w u) (hv : Small w v) (hm : 0 ≤ M)
    (hd : Estimate w (u-v) M) (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖q.rhs u t x - q.rhs v t x‖ ≤ M/16 * w.cost (1-‖x‖) t := by
  have hr := w.nonneg t
  have hw := weight_pos hx
  have ha := (q.free.lip ht hx (hu.2.val t ht x hx) (hv.2.val t ht x hx)).trans
    (mul_le_mul_of_nonneg_left (hd.val _ ht _ hx) (by positivity))
  have hb := (q.linear.lip ht hx (hu.2.val t ht x hx) (hv.2.val t ht x hx)).trans
    (mul_le_mul_of_nonneg_left (hd.val _ ht _ hx) (by positivity))
  have hg := q.linear.size t ht x (unit hx) _ (hv.unit ht hx)
  let J := fderiv ℂ (u t) x
  let K := fderiv ℂ (v t) x
  let B := q.B t x (u t x)
  let C := q.B t x (v t x)
  have hj : ‖J q.e‖ ≤ (1/2)/w.weight t x :=
    (J.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) q.direction).trans
      (hu.2.grad _ ht _ hx))
  have hk : ‖(J-K) q.e‖ ≤ M / w.weight t x :=
    ((J-K).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) q.direction).trans
      (hd.diff hu.1 hv.1 ht hx))

  have he : q.rhs u t x - q.rhs v t x =
      (q.A t x (u t x) - q.A t x (v t x)) + (B-C) (J q.e) + C ((J-K) q.e) := by
    simp only [sub_apply, map_sub, J,K,B,C,rhs]
    abel
  have h₁ := ((B-C).le_opNorm (J q.e)).trans
    (mul_le_mul hb hj (norm_nonneg _) (by positivity))
  have h₂ := (C.le_opNorm ((J-K) q.e)).trans
    (mul_le_mul hg hk (norm_nonneg _) (by positivity))
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ha h₁)) h₂).trans ?_)
  rw [cost_eq]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (weight_le w t x) (mul_nonneg hm hr)]

variable [FiniteDimensional ℂ X] [CompleteSpace E]

theorem source_difference (hu : Small w u) (hv : Small w v) (hm : 0 ≤ M)
    (hd : Estimate w (u-v) M) : Source w (q.force u - q.force v) (M/16) := by
  have hu' := q.source hu
  have hv' := q.source hv
  refine ⟨by positivity, fun _ ht => (hu'.slice _ ht).sub (hv'.slice _ ht),
    fun _ hs => (hu'.start _ hs).sub (hv'.start _ hs), ?_⟩
  intro t ht s hs x hx
  simp only [Pi.sub_apply, force]
  rw [neg_sub_neg, ← map_sub, ← neg_sub, map_neg]
  exact (q.norm_force ht hs hx _).trans (q.change hu hv hm hd hs.1 hx)

/-- The quasilinear Volterra operator contracts with ratio at most one half. -/
theorem contraction : Contraction w q.next := by
  constructor
  · intro u hu
    have hf := q.source hu
    refine ⟨hf.regular, fun _ ht _ hx => (hf.value ht hx).trans (by norm_num), ?_⟩
    intro t ht x hx
    exact (hf.estimate.grad _ ht _ hx).trans
      (div_le_div_of_nonneg_right (by norm_num) (weight_pos hx).le)
  · intro u v M hu hv hm hd
    have he := (q.source hu).sub_estimate (q.source hv) (q.source_difference hu hv hm hd)
    rw [show 8 * (M/16) = M/2 by ring] at he
    exact he

theorem small : Small w q.solve := q.contraction.bound

theorem integral_eq (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    q.solve t x = ∫ s in w.future t, -(q.P t s x (q.rhs q.solve s x)) :=
  q.contraction.fixed ht hx

theorem tail_estimate (ht : t ∈ w.times) (hx : x ∈ w.disk t) :
    ‖q.solve t x‖ ≤ 1/64 / w.weight t x * w.tail t := by
  rw [q.integral_eq ht hx]
  exact (q.source q.small).endpoint ht hx

end Evolution

end
end Tidal.Disk
