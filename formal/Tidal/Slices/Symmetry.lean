import Tidal.Ribbon.Tube

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


theorem zero (x : State) : shift 0 x = x := by
  ext i
  fin_cases i <;> simp [shift]

theorem add (s t : ℝ) (x : State) : shift s (shift t x) = shift (s+t) x := by
  ext i
  fin_cases i <;> simp [shift,exp_add] <;> ring

theorem smooth (s : ℝ) : Differentiable ℝ (shift s) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [shift] <;> fun_prop

theorem ae {P : State → Prop} (s : ℝ) (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (shift s x) := by
  rw [ae_iff]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (smooth (-s)).differentiableOn (ae_iff.mp h))
  exact fun x hx => ⟨_,hx,by rw [add,neg_add_cancel,zero]⟩

theorem speed_eq (s : ℝ) (x : State) : speed (shift s x) = exp (-s) * speed x :=
  (abs_mul _ _).trans (by rw [abs_of_pos (exp_pos _)]; rfl)

theorem gap_eq (s : ℝ) (x : State) : gap (shift s x) = exp (-s) * gap x := by
  rw [gap,energy,speed_eq,mul_pow,mul_pow,← mul_sub,sqrt_mul (sq_nonneg _),
    sqrt_sq (exp_pos _).le]
  rfl

theorem invariant (s : ℝ) (x : State) : reading (shift s x) = reading x := by
  change speed (shift s x) / (State.h (shift s x) + gap (shift s x)) = speed x / (State.h x + gap x)
  rw [energy,gap_eq,speed_eq,← mul_add,mul_div_mul_left _ _ (exp_pos _).ne']

theorem zeros (s t : ℝ) (x : State) :
    t ∈ zeroes (shift s x) ↔ exp (-s)*t ∈ zeroes x := by
  change 0 < t ∧ _ ↔ 0 < exp (-s)*t ∧ _
  rw [mul_pos_iff_of_pos_left (exp_pos _)]
  exact and_congr_right fun ht => by rw [action s ht.le]; rfl

theorem step (s : ℝ) (x : State) :
    advance (shift s x) = shift s (advance x) := by
  have he : zeroes (shift s x) = (fun t => exp s*t) '' zeroes x := by
    ext t
    rw [zeros]
    constructor
    · exact fun ht => ⟨_,ht,by dsimp; rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]⟩
    rintro ⟨t,ht,rfl⟩
    rwa [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  rw [advance,action _ (next_nonneg _),Selection.next,he]
  rcases (zeroes x).eq_empty_or_nonempty with hz|hz
  · simp [hz,advance,Selection.next]
  rw [show sInf ((fun t => exp s*t) '' zeroes x) = exp s * sInf (zeroes x) from
    ((OrderIso.mulLeft₀ (exp s) (exp_pos s)).map_csInf' hz ⟨0,fun _ hh => hh.1.le⟩).symm]
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  rfl

theorem phase_eq (s : ℝ) (x : State) : angle (shift s x) = angle x := by
  have he : readings (shift s x) = readings x := by
    funext i
    have ha : advance^[i] (shift s x) = shift s (advance^[i] x) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step]
    rw [readings,ha,invariant]
    rfl
  rw [angle,he]
  rfl

end
end Tidal.Slices
