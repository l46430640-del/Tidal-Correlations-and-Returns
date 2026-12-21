import Tidal.Snapshot.Observe
import Tidal.Snapshot.Record

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

/-- One marked pair of tidal tensors at an arbitrary regular event
gives both its area and the full areal Cauchy record on that slice. -/
theorem reconstruct (h : Returns.Initial g o κ c θ) (T x : ℝ) :
    let M := g.physical (T,x)
    choose M ≠ 0 ∧ (decode M).area g.K = exp (-T) ∧
      (decode M).record g.K κ x c = g.g.record T := by
  obtain ⟨q,_,hT,hg⟩ := h.entire T
  let e := Returns.base q κ c θ
  let t := e.time T
  have ht : q.a ≤ t := e.time_mem T
  have he : Landing.clock q κ t = T := Reference.right (r := e) hT
  obtain ⟨hv,σ,hs,hd⟩ := polar_data (Returns.copy (Returns.represents hg) ht x)
  rw [he] at hv hd
  have hx := hg.slices t ht
  rw [he] at hx
  dsimp only
  rw [hd,area ht hs g.positive,he,record ht hs g.positive]
  exact ⟨hv,rfl,hx.symm⟩

/-- Neither the time nor the choice of angular origin need be fixed.
Only the two reduced solutions are compared here. -/
theorem rigidity (hg : Returns.Initial g o κ c θ) (hf : Returns.Initial f q κ c α)
    (hK : g.K = f.K) (hM : g.physical (T,x) = f.physical (U,x)) :
    T = U ∧ g.g = f.g := by
  obtain ⟨_,ha,he⟩ := reconstruct hg T x
  obtain ⟨_,hb,hd⟩ := reconstruct hf U x
  rw [hM,hK,hb] at ha
  have ht := neg_inj.mp (exp_injective ha)
  subst U
  rw [hM,hK,hd] at he
  have hP : g.P = f.P := mul_left_cancel₀ (exp_pos κ).ne' (hg.period.trans hf.period.symm)
  have hh := f.solution.through T
  rw [← hP,he] at hh
  exact ⟨rfl,Returns.same g.period (g.solution.through T) hh⟩

theorem unique (hg : Returns.Initial g o κ c θ) (hf : Returns.Initial f q κ c α)
    (hK : g.K = f.K) (hA : g.A = f.A) (hB : g.b = f.b)
    (hM : g.physical (T,x) = f.physical (U,x)) : T = U ∧ g = f := by
  obtain ⟨ht,h⟩ := rigidity hg hf hK hM
  have hP : g.P = f.P := mul_left_cancel₀ (exp_pos κ).ne' (hg.period.trans hf.period.symm)
  cases g
  cases f
  simp only at hP hA hK hB h
  subst_vars
  exact ⟨rfl,rfl⟩

end
end Tidal.Snapshot
