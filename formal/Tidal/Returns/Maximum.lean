import Tidal.Returns.Projection
import Tidal.Transits.Axial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

open Tidal.Frame Panorama
variable {v m : ℝ}

def Dominant (s : Model) (p : Point) :=
  ∀ e, Gauge.Ortho e → Optics.electric (s.rest p e) < Optics.magnetic (s.rest p e)

variable (h : Represents r s.g) (hw : w.o = r.o) (ht : r.o.a < t)
include h hw ht

theorem summit (hp : Peak w i v (r.angle z)) (hi : t ∈ Pulse.arc w i)
    (hl : IsLocalMax (length s z) (r.clock t)) : Peak w i t (r.angle z) := by
  suffices t = v by rwa [this]
  apply (Passage.summit hp hi).mp
  rw [hw]
  filter_upwards [(Reference.clock_diff ht.le).continuousAt.eventually hl,
    le_mem_nhds ht] with u hu ha
  change length s z (r.clock u) ≤ length s z (r.clock t) at hu
  rw [show length s z (r.clock u) = _ from (copy h ha z).length,
    show length s z (r.clock t) = _ from (copy h ht.le z).length] at hu
  exact le_of_mul_le_mul_left hu (exp_pos _)

theorem top (hp : Peak w i t (r.angle z)) :
    crest s (r.clock t) z ∧ Dominant s (r.site t z) ∧
    ∀ m, Reading s (r.site t z) m → Estimate w i m := by
  have hc := copy h ht.le z
  have hv := hp.strict
  have hh := hp.tilt_zero
  rw [hw] at hv hh
  refine ⟨?_,fun _ he => hc.peak_difference hh he,fun _ he => hc.infer hw hp he⟩
  obtain ⟨hm,h₁,h₂,h₃⟩ := hv
  have hf : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun u => U r.o u (r.angle z)) u :=
    (le_mem_nhds ht : ∀ᶠ u in 𝓝 t, r.o.a ≤ u).mono fun _ hu =>
      (du hu _).differentiableAt
  have hl : ∀ᶠ T in 𝓝 (r.clock t),
      length s z T = exp (r.F/2)*U r.o (r.time T) (r.angle z) := by
    filter_upwards [le_mem_nhds (r.order self_mem_Ici ht.le ht)] with T hT
    have he := (copy h (r.time_mem T) z).length
    rwa [Reference.site,Reference.right hT] at he
  obtain ⟨hu,he⟩ := Reference.pullback ht hf hl h₁ h₂
  refine ⟨?_,hu,_,div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (exp_pos _) h₃) (sq_pos_of_pos (r.o.npos ht.le)),he⟩
  filter_upwards [hl] with T hT
  change length s z T ≤ length s z (r.clock t)
  rw [hT,show length s z (r.clock t) = _ from hc.length]
  exact mul_le_mul_of_nonneg_left (hm _) (exp_pos _).le

theorem maximum_iff (hp : Peak w i v (r.angle z)) (hi : Site w i t) :
    IsLocalMax (length s z) (r.clock t) ↔ s.pi (r.site t z) 0 0 = 0 := by
  rw [(copy h ht.le z).axial,← hw,Passage.axial,div_eq_zero_iff,mul_eq_zero,
    or_iff_right hi.nz,or_iff_left (gain_pos hi.active _).ne',← Transits.peak_iff hp hi.arc]
  exact ⟨summit h hw ht hp hi.arc,fun hv => (top h hw ht hv).1.1⟩

end
end Tidal.Returns
