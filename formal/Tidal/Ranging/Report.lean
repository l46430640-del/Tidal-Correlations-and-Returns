import Tidal.Ranging.Phase
import Tidal.Ranging.Noise

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

namespace Point
open Letter.Tilt Sharp
variable {p : Point C δ} {w : ℕ → Point C δ} {σ : ℕ → ℂ}

open Spectral

def observed (p : Point C δ) (V : Particle.Velocity) :=
  ratio (Boost.rest p.pose (lapse p.a.o p.t p.θ) V)

structure Report (p : Point C δ) (K : ℝ) : Prop where
  brief : |p.a.o.s p.t| ≤ K*log p.date
  nonzero : p.value ≠ 0
  initial : |p.q-p.shape| ≤ exp (K*log p.date-2*p.date)
  index : ∀ σ, weight σ*|spread σ-p.shape| ≤ exp (K*log p.date)*p.loss σ
  unit : ∀ V : Particle.Velocity, V.unit →
    spread p.value = p.observed V ∧
    |p.observed V-p.shape| ≤ exp (K*log p.date-2*p.floor) ∧
    p.Resolution (p.observed V) (K+4)

theorem report (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∃ A, ∀ p : Point C δ, A ≤ p.date → Report p K := by
  obtain ⟨K,hK,A,h⟩ := polynomial C hd
  obtain ⟨L,_,B,hl⟩ := raw C δ
  obtain ⟨D,hD⟩ := eventually_atTop.mp (joint_separation C)
  have hk := hK.trans_le (le_max_left K L)
  refine ⟨max K L,hk,max (max A B) (max D 1),?_⟩
  intro p hp
  simp only [max_le_iff] at hp
  have ht := log_nonneg hp.2.2
  have he (σ) := monotone p σ (mul_le_mul_of_nonneg_right (le_max_left K L) ht)
    (h p hp.1.1 σ)
  have hh := (hl p hp.1.2).trans (exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (le_max_right K L) ht) _))
  obtain ⟨hs,hn,hu,_⟩ := he 0
  refine ⟨hs,hn,hh,fun σ => (he σ).2.2.2,fun V hv => ?_⟩
  have ht' : spread p.value = p.observed V :=
    exact_ratio (pose_valid (active p.arc) _) (lapse_pos (active p.arc) _) hv hn
  rw [← ht']
  exact ⟨rfl,hu,exact_side hk p hp.2.2 (hD _ hp.2.1) (hh.trans (exp_le_exp.mpr
    (by have hi : p.floor ≤ p.date := min_le_left ..; linarith only [hi]))) hu⟩

end Point

end
end Tidal.Ranging
