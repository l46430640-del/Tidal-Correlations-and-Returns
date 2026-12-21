import Tidal.Recover.Harmonic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}

structure Low (o : Orbit) (κ c θ : ℝ) (k : ℕ) (C : ℝ) : Prop where
  large : 1 ≤ C
  q : ∀ s x, Control 1 k x (cut (originalQ o κ c θ) s) C
  z : ∀ s x, Control 1 k x (cut (originalZ o κ θ) s) C

theorem low (o : Orbit) (κ c θ : ℝ) (k : ℕ) : ∃ C, Low o κ c θ k C := by
  let H := o.h o.a
  let D := H*(1+|exp κ|)^k
  let B := |c|+|(exp κ)⁻¹| *(2*H+D)
  let E := |(0:ℝ)|+|(exp κ)⁻¹| *(o.R o.a+H+D)
  refine ⟨max 1 (max B E),le_max_left _ _,fun s x => ?_,fun s x => ?_⟩
  · have ht := Barrier.active o s
    have hh : |2*o.h (Barrier.time o s)| ≤ 2*o.h o.a := by
      rw [abs_of_pos (mul_pos two_pos (o.hpos ht))]
      exact mul_le_mul_of_nonneg_left (o.h_le le_rfl ht) two_pos.le
    exact (single_mode hh (radial_bound ht).2.2 κ θ (exp κ) c x k).mono
      ((le_max_left _ E).trans (le_max_right _ _))
  · have ht := Barrier.active o s
    have hh := single_mode (radial_bound ht).1 (radial_bound ht).2.1 κ θ (exp κ) 0 x k
    apply (hh.mono ((le_max_right B _).trans (le_max_right _ _))).cong
    filter_upwards with y
    simp only [cut,originalZ,originalF,original,Takeoff.circle,Barrier.clock,neg_add,neg_neg,
      exp_add,exp_log (Frame.cone_pos _ _),Orbit.j]
    rw [Frame.cone]
    rw [← Meridian.area ht κ]
    field_simp
    ring

end
end Tidal.Recover
