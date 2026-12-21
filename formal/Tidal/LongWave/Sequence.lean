import Tidal.LongWave.Horizon

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}
open Reduced Landing Horizon Quadrature
variable {g : World} {A B c θ κ P : ℝ} {R V : ℝ → ℝ}

theorem cross_h (h : o.s t = 0) (ht : o.a ≤ t) :
    State.h (crossData (State.chart o t)) = o.h t := by
  rw [← chart_h ht]
  simp [State.h,State.n,State.j,State.φ,crossData,State.chart,h]

/-- The scale factor b can be fixed using just a lower bound for the
homogeneous momentum and an upper bound for its energy. -/
theorem sequence (h₀ : y 0 = 0) (h₁ : y 1 = 0) (hp : 2*a < y 2)
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1) (hc : State.h y < C)
    (hbc : 4*C*b ≤ a^2) :
    ∃ (w : ℕ → Orbit) (D : ℕ → ℝ), (∀ k, Generic.Survey (w k) (D k)) ∧
      (∀ k, (w k).s 0 = 0) ∧ (∀ᶠ k in atTop, Entry (w k) a b C) ∧
      Tendsto (fun k => (w k).T 0) atTop atTop ∧
      Tendsto (fun k => crossData (State.chart (w k) 0)) atTop (𝓝 y) := by
  have hc' := (State.hpos y).trans hc
  obtain ⟨w,D,hs,hd,ht,hy⟩ := approach h₀ h₁ (by linarith : 0 < y 2)
    (show 0 < driftRate b C by unfold driftRate; positivity)
  rw [show crossData y = y by funext i; fin_cases i <;> first | exact h₀.symm | exact h₁.symm | rfl]
    at hy
  refine ⟨w,D,hs,fun i => (hd i).1,?_,ht,hy⟩
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).div_const (2*C)
  simp only [zero_div] at he
  filter_upwards [ht.eventually (eventually_ge_atTop 0),he.eventually (ge_mem_nhds ha),
    (Selection.cont_h.continuousAt.tendsto.comp hy).eventually (gt_mem_nhds hc),
    (tendsto_pi_nhds.mp hy 2).eventually (lt_mem_nhds hp)] with i h₁ h₂ h₃ h₄
  have hz := (hs i).zero
  refine ⟨hz,by rw [hz]; exact (hd i).1,?_,?_,ha,hb,hb',hbc,by rwa [hz],?_,(hd i).2⟩
  · rw [hz,← cross_h (hd i).1 hz.le]
    exact h₃.le
  · rw [hz]; exact h₄.le
  unfold delay
  rw [hz,← mul_div_assoc,mul_comm]
  simpa only [Function.comp_apply,pow_one] using h₂

def offset (o : Orbit) (A : ℝ) := A - o.T 0

theorem placed (h₀ : o.a = 0) (A : ℝ) : clock o (offset o A) o.a = A := by
  rw [clock,offset,h₀]; ring

theorem wide {w : ℕ → Orbit} (ht : Tendsto (fun k => (w k).T 0) atTop atTop) (A : ℝ) :
    Tendsto (fun k => exp (offset (w k) A)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_atBot.2 fun u =>
    (ht.eventually (eventually_ge_atTop (A-u))).mono fun _ hu => sub_le_comm.mp hu)

end
end Tidal.LongWave
