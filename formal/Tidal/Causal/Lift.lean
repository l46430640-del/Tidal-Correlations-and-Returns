import Tidal.Causal.Attain

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

variable {A B β r C c x y v : ℝ} {o : Orbit} {g : Weaver.Metric}

/-- A horizontal signal with both Killing coordinates lifted. -/
def Lift (g : Weaver.Metric) (o : Orbit) (A x v : ℝ) (ξ η : ℝ → ℝ) : Prop :=
  ∀ T ≥ A, let p := event o A x v T
    let d := tangent g p (v*radialSpeed o T)
    HasDerivAt ξ d.x T ∧ HasDerivAt η d.y T ∧ HasDerivAt (angle o A x v) d.b T ∧
      Frame.inner (Vacuum.eval g p d) (Vacuum.eval g p d) = Vacuum.N g p^2*(v^2-1)

private theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (A X : ℝ) :
    ∃ ξ : ℝ → ℝ, ξ A = X ∧ ∀ t, HasDerivAt ξ (f t) t := by
  refine ⟨fun t => X+∫ y in A..t, f y,by simp,fun t => ?_⟩
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add X

namespace Window
variable (w : Window g o C β r c) (ha : o.T o.a ≤ A) (hs : Clear β r (A,x))
include w ha hs

theorem lift (hv : |v| ≤ 1) (X Y : ℝ) :
    ∃ ξ η, ξ A = X ∧ η A = Y ∧ Lift g o A x v ξ η := by
  have he : Continuous (event o A x v) :=
    Weaver.radius_smooth.continuous.comp
      (continuous_id.prodMk (smooth_angle o A x v).continuous)
  have hp (t) : 0 < (event o A x v t).1 := exp_pos _
  have hG : Continuous (g.G ∘ event o A x v) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((w.regular.G.smooth (hp t)).continuousAt).comp he.continuousAt
  have hH : Continuous (g.H ∘ event o A x v) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((w.regular.H.smooth (hp t)).continuousAt).comp he.continuousAt
  have hv' : Continuous (fun t => v*radialSpeed o t) := continuous_const.mul (continuous_speed o)
  obtain ⟨ξ,hx,hξ⟩ := primitive (hG.neg.mul hv') A X
  obtain ⟨η,hy,hη⟩ := primitive (hH.neg.mul hv') A Y
  exact ⟨ξ,η,hx,hy,fun T hT => ⟨hξ T,hη T,dangle _ _ _ _ _,w.null ha hs hv hT⟩⟩

theorem attainable (hb : A ≤ B) (X Y : ℝ) :
    |y-x| ≤ radius o A B ↔
      ∃ v, |v| ≤ 1 ∧ angle o A x v B = y ∧
        ∃ ξ η, ξ A = X ∧ η A = Y ∧ Lift g o A x v ξ η := by
  constructor
  · intro h
    by_cases hz : radius o A B = 0
    · rw [hz,abs_nonpos_iff,sub_eq_zero] at h
      have hv : |(0:ℝ)| ≤ 1 := by simp
      exact ⟨0,hv,by simp [angle,h],w.lift ha hs hv X Y⟩
    let v := (y-x)/radius o A B
    have hp : 0 < radius o A B := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hz)
    have hv : |v| ≤ 1 := by
      unfold v
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      exact h
    refine ⟨v,hv,?_,w.lift ha hs hv X Y⟩
    unfold angle v
    rw [div_mul_cancel₀ _ hz]
    ring
  rintro ⟨v,hv,rfl,_⟩
  exact (w.sharp ha hs hb).2 ⟨_,w.ray ha hs hv hb,zero_angle _ _ _ _,rfl⟩

end Window

theorem Window.limit (w : Window g o C β r c) (ha : o.T o.a ≤ A) (hs : Clear β r (A,x)) :
    IsLUB {d | ∃ T θ a b, Ray g T θ a b ∧ T a = A ∧ θ a = x ∧ d = |θ b-x|}
      (horizon o A) := by
  constructor
  · rintro _ ⟨T,θ,a,b,h,rfl,rfl,rfl⟩
    have hm := h.mono (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
    refine (w.extent h ha hs).trans ?_
    rw [truncated w.controlled ha hm]
    exact sub_le_self _ (setIntegral_nonneg measurableSet_Ioi fun _ _ => (positive _ _).le)
  intro z hz
  apply le_of_tendsto (tends w.controlled ha)
  filter_upwards [eventually_ge_atTop A] with B hb
  obtain ⟨θ,hθ,hx,he⟩ := (w.sharp ha hs hb).1
  exact hz ⟨_,_,_,_,hθ,rfl,hx,he⟩

end
end Tidal.Causal
