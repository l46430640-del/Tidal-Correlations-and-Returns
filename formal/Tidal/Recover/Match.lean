import Tidal.Recover.Bound

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}
variable {w : ℝ}

theorem remove (ha : 0 ≤ A) (hw : 0 < w) (hu : w ≤ exp (-A/2))
    (hb : 0 ≤ B) (he : B ≤ exp A) (hm : k+10 ≤ m) :
    B*w^m ≤ w^k*exp (-4*A) := by
  have hv := hu.trans (exp_le_one_iff.mpr (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le hv hm) hb)
  rw [pow_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul he (pow_le_pow_left₀ hw.le hu 10) (by positivity) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast; linarith

theorem unweight (ha : 0 ≤ A) (hw : 0 < w) (hu : w ≤ exp (-A/2))
    (hb : 0 ≤ B) (he : B ≤ exp A) (hm : k+10 ≤ m) {d : Piece}
    (h : Cost A w B (m-1) p d x) (j : Signal) (hj : m ≤ order (m-1) j) :
    Control 1 k x (signal p A j-signal d A j) (exp (-4*A)) :=
  ((h j).lower (show k ≤ m-1 by omega)).release hw
    (hu.trans (exp_le_one_iff.mpr (by linarith))) (remove ha hw hu hb he (hm.trans hj))

theorem initial (ht : o.a ≤ t) (ha : 0 ≤ clock o κ t)
    (hw : 0 < w) (hu : w ≤ exp (-clock o κ t/2)) (hb : 0 ≤ B) (he : B ≤ exp (clock o κ t))
    (hm : k+10 ≤ m) (h : Quadrature.Through P (clock o κ t) p g)
    (hc : Cost (clock o κ t) w B (m-1) p (base o (exp κ) c t θ) x) :
    Control 1 k x (cut (df g o κ θ) (Barrier.start o t)) (exp (-4*clock o κ t)) ∧
    Control 1 k x (cut (dq g o κ c θ) (Barrier.start o t)) (exp (-4*clock o κ t)) := by
  have hf := unweight ha hw hu hb he hm hc (.inl .f)
    (by simp [order]; omega)
  have hq := unweight ha hw hu hb he hm hc (.inr none)
    (by simp [order]; omega)
  have ht' := Barrier.initial ht
  have h₁ : cut (df g o κ θ) (Barrier.start o t) =
      p.p .f - original o (exp κ) t θ .f := by
    funext y
    simp only [cut,df,pull,Barrier.clock,originalF,ht',Pi.sub_apply]
    rw [show g.f (clock o κ t,y) = p.p .f y from congrFun h.initial_f y]
  have h₂ : cut (dq g o κ c θ) (Barrier.start o t) =
      p.q - (base o (exp κ) c t θ).q := by
    funext y
    simp only [cut,dq,pull,Barrier.clock,originalQ,ht',Pi.sub_apply,base]
    rw [show g.q (clock o κ t,y) = p.q y from congrFun h.initial_q y]
  rw [h₁,h₂]
  exact ⟨hf,hq⟩

end
end Tidal.Recover
