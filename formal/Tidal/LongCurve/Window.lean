import Tidal.LongCurve.Rate
import Tidal.Insertion.Chosen

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}

def base (g : World) (E : ℝ) : Datum := ![momentum g E,Homogeneous.density g E,log (Homogeneous.φ g E)]

theorem initial (g : World) (E : ℝ) : launch 0 (base g E) = origin g E := rfl

theorem nearby (h : Bounds a b C) (hp : 2*a < momentum g E) (he : energy g E < C) (k : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ᵐ v ∂volume, Plenty k (Select a b C m (base g E) v) := by
  let D := base g E
  have hn : 0 < D 1 := positive ..
  have hc : ContinuousAt (launch 0) D := by
    apply continuousAt_pi.mpr
    intro i
    have hl : ContinuousAt (fun z : Datum => log (z 1)) D :=
      (continuous_apply 1).continuousAt.log hn.ne'
    fin_cases i
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (continuous_apply 0).continuousAt
    · exact hl
    exact (continuous_apply 2).continuousAt
  have hh : State.h (launch 0 D) < C := (value g E).trans_lt he
  have hf : ∀ᶠ z in 𝓝 D, Fits a C z := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds
      (show 2*a < D 0 from hp)),(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hn),
      (Selection.cont_h.continuousAt.comp hc).eventually (gt_mem_nhds hh)] with z h₁ h₂ h₃
    exact ⟨(mem_Ioi.mp h₁).le,h₂,(mem_Iio.mp h₃).le⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  exact along measurableSet_ball (ball_mem_nhds _ hr) h (fun _ hz => hs hz) k

theorem constants (h : Branch P g) :
    ∃ a b C, Bounds a b C ∧ ∀ E, 2*a < momentum g E ∧ energy g E < C := by
  let a := momentum g 0/4
  let C := max 1 (energy g 0+1)
  have hp := h.p_pos 0
  have ha : 0 < a := by unfold a; positivity
  have hc : 1 ≤ C := le_max_left ..
  have he := one_pos.trans_le hc
  refine ⟨a,min 1 (a^2/(16*C)),C,⟨hc,ha,by positivity,min_le_left ..,
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)⟩,fun E => ?_⟩
  rw [h.H_eq E 0,h.p_eq E 0]
  exact ⟨by unfold a; linarith,lt_max_of_lt_right (by linarith)⟩

theorem slice (h : Branch P g) (hd : 0 < d) (β : ℝ) (A : ℝ) (k : ℕ) :
    ∃ E ≥ A, ∃ a b C, ∃ m : ℕ, 2 ≤ m ∧ β⁻¹*exp (-E) ≤ d/64 ∧
      2*exp (-E)/b ≤ d/64 ∧ ∀ᵐ v ∂volume, Plenty k (Select a b C m (base g E) v) := by
  obtain ⟨a,b,C,h₀,he⟩ := constants h
  have ht := tendsto_exp_neg_atTop_nhds_zero
  have h₁ : Tendsto (fun E => β⁻¹*exp (-E)) atTop (𝓝 0) := by
    simpa using! ht.const_mul β⁻¹
  have h₂ : Tendsto (fun E => 2*exp (-E)/b) atTop (𝓝 0) := by
    simpa using! (ht.const_mul 2).div_const b
  have hr : 0 < d/64 := by positivity
  obtain ⟨E,hE,hE',hr'⟩ := ((eventually_ge_atTop A).and
    ((h₁.eventually (ge_mem_nhds hr)).and (h₂.eventually (ge_mem_nhds hr)))).exists
  obtain ⟨m,hm,hs⟩ := nearby h₀ (he E).1 (he E).2 k
  exact ⟨E,hE,a,b,C,m,hm,hE',hr',hs⟩

end
end Tidal.LongCurve
