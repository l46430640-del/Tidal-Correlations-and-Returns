import Tidal.Paths.Lapse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

theorem elapsed_smooth (s : Model) (x : ℝ) : ContDiff ℝ 1 (elapsed s x) := by
  rw [contDiff_one_iff_deriv]
  have hc : Continuous (fun t => s.N (t,x)) :=
    s.smooth_N.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨fun t => (delapsed s x t).differentiableAt,hc.congr fun t => (delapsed s x t).deriv.symm⟩

theorem Route.Causal.width (h : γ.Causal s a b) (hy : ∀ t ∈ Icc a b,
    s.N (γ.point t) ≤ K*s.N (γ.T t,y)) :
    γ.length s a b ≤ K*(elapsed s y (γ.T b)-elapsed s y (γ.T a)) := by
  have hc (t : ℝ) : HasDerivAt (fun t => K*elapsed s y t) (K*s.N (t,y)) t :=
    (delapsed s y t).const_mul K
  have hi : ∀ᵐ t : ℝ, t ∈ Icc a b →
      |deriv (γ.length s a) t| ≤ K*s.N (γ.T t,y)*deriv γ.T t := by
    filter_upwards [h.past.directed] with t ht hh
    obtain ⟨hp,v,ho,_,hv⟩ := ht hh
    apply le_trans _ (mul_le_mul_of_nonneg_right (hy _ hh) hp)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (s.Npos _).le hp)
    rw [sq_abs]
    unfold Model.metric Frame.inner at hv
    rw [show s.eval (γ.T t,γ.x t) v Axis.O = s.N (γ.point t)*deriv γ.T t
      from congrArg (s.N (γ.point t)*·) ho] at hv
    unfold Route.point at hv ⊢
    nlinarith only [hv,sq_nonneg (s.eval (γ.T t,γ.x t) v Axis.X),
      sq_nonneg (s.eval (γ.T t,γ.x t) v Axis.Y),sq_nonneg (s.eval (γ.T t,γ.x t) v Axis.B)]
  have hh := Causal.compare (G := fun t => K*elapsed s y t) (v := fun t => K*s.N (t,y))
    hc (contDiff_const.mul (elapsed_smooth s y)) h.order h.time h.past.clock hi
  rw [← mul_sub,show γ.length s a a = 0 by simp [length],sub_zero] at hh
  exact (le_abs_self _).trans hh

theorem Route.Runs.add (h : γ.Runs s a) (hi : a ≤ i) (hj : i ≤ j) :
    γ.length s a i + γ.length s i j = γ.length s a j :=
  intervalIntegral.integral_add_adjacent_intervals (h.past i hi).integrable
    (h.segment hi hj).integrable

end
end Tidal.Paths
