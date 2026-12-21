import Tidal.Dilation.Route

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

open Paths
variable {γ : Route}

theorem Related.causal (h : Related s m k) (hc : γ.Causal m a b) :
    (project s m k γ).Causal s a b := by
  refine ⟨hc.order,hc.time,hc.position,(hc.first.const_mul _).add (shift_ac _ _ _ _ hc.position),
    (hc.second.const_mul _).add (shift_ac _ _ _ _ hc.position),?_⟩
  filter_upwards [hc.directed,h.dilation hc] with t ht he hh
  exact ⟨(ht hh).1,(he hh).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (ht hh).2)⟩

theorem Related.duration (h : Related s m k) (hc : γ.Causal m a b) :
    (project s m k γ).length s a b = k*γ.length m a b := by
  rw [Route.length,Route.length,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.dilation hc] with t ht hh
  rw [uIoc_of_le hc.order] at hh
  have he := ht (Ioc_subset_Icc_self hh)
  dsimp only at he
  rw [Route.rate,Route.rate,he,← mul_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.pos.le]

theorem Related.reverse (h : Related s m k) : Related m s k⁻¹ :=
  ⟨inv_pos.mpr h.pos,h.same.symm,by rw [h.twist,inv_mul_cancel_left₀ h.pos.ne']⟩

def Admits (s : Model) (a b : ℝ) (T x : ℝ → ℝ) (d : ℝ) :=
  ∃ γ : Route, γ.T = T ∧ γ.x = x ∧ γ.Causal s a b ∧ γ.length s a b = d

/-- For a fixed projected itinerary the whole set of attainable
clock readings scales, with no restriction on winding. -/
theorem Related.reach (h : Related s m k) (a b : ℝ) (T x : ℝ → ℝ) (d : ℝ) :
    Admits m a b T x d ↔ Admits s a b T x (k*d) := by
  constructor
  · rintro ⟨γ,hT,hx,hγ,hd⟩
    exact ⟨project s m k γ,hT,hx,h.causal hγ,by rw [h.duration hγ,hd]⟩
  rintro ⟨γ,hT,hx,hγ,hd⟩
  exact ⟨project m s k⁻¹ γ,hT,hx,h.reverse.causal hγ,by
     rw [h.reverse.duration hγ,hd,inv_mul_cancel_left₀ h.pos.ne']⟩

end
end Tidal.Dilation
