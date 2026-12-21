import Tidal.Transits.Offset
import Tidal.Passage.Drifting

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage Surge

def oriented (a : Train) (i : ℕ) (γ : ℝ → ℝ) (t : ℝ) :=
  dir a i * Taub.ξ (a.o.s t) (γ t)

namespace Travel
variable (h : Travel a i γ δ) (hi : Band a i)
include h hi

theorem monotone (hb : 2*small a i < δ) : StrictMonoOn (oriented a i γ) (zone a i) := by
  intro t ht u hu he
  have hp := h.positive
  have hd := h.shifts ht hu he.le
  have hr := optical ht hu he.le hi
  have hs := sweep a i (hi.between ht).arc (hi.between hu).arc he
  have hm : |Taub.offset (γ u)-Taub.offset (γ t)| < dir a i*a.o.s u-dir a i*a.o.s t :=
    hd.trans_lt ((div_lt_iff₀ hp).mpr (hr.trans_lt
      (by rw [mul_comm _ δ]; exact mul_lt_mul_of_pos_right hb (sub_pos.mpr hs))))
  rw [oriented,oriented,Taub.ξ,Taub.ξ,mul_add,mul_add]
  have hl := (abs_lt.mp ((abs_dir a i _).trans_lt hm)).1
  rw [mul_sub] at hl
  linarith only [hl]

theorem zero (hb : 2*small a i < δ)
    (hs : ∀ θ : ℝ, δ ≤ |sin θ| → Peak a i (Zoom.pivot a i θ) θ) :
    ∃ t, Peak a i t (γ t) ∧ ∀ u ∈ zone a i, axial a.o (γ u) u = 0 ↔ u = t := by
  have hl := left_mem_Icc.mpr hi.ordered.le
  have hr := right_mem_Icc.mpr hi.ordered.le
  have hc : ContinuousOn (oriented a i γ) (zone a i) := by
    intro t ht
    have ht' := ((a.o.flow _ (hi.between ht).active).hs).continuousAt.continuousWithinAt
      (s := zone a i)
    exact (ht'.add ((offset (h.off ht)).comp_continuousWithinAt
      (h.motion t ht))).const_mul _
  have hd : (0:ℝ) ∈ Ioo (oriented a i γ (incoming a i)) (oriented a i γ (outgoing a i)) := by
    have hm (t : ℝ) (ht : t ∈ zone a i) :=
      abs_lt.mp ((abs_dir a i _).trans_lt (hs _ (h.stays _ ht)).inside)
    rw [oriented,oriented,Taub.ξ,Taub.ξ,mul_add,mul_add,hi.edges.1,hi.edges.2]
    exact ⟨by linarith only [(hm _ hl).2],by linarith only [(hm _ hr).1]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hi.ordered.le hc hd
  have hd' : dir a i ≠ 0 := by rcases (orientation a i).1 with h|h <;> simp [h]
  have hv := (mul_eq_zero.mp he).resolve_left hd'
  have hh : level a i (γ t) t = 0 := by
    rw [level,(Taub.shifted (h.off (Ioo_subset_Icc_self ht)) _).2.1,hv,tanh_zero,mul_zero]
  refine ⟨t,peak_of_zero hi ht (h.off (Ioo_subset_Icc_self ht)) hh,fun u hu => ?_⟩
  rw [(hi.between hu).zero]
  constructor
  · intro h₁
    rw [level,(Taub.shifted (h.off hu) _).2.1,tanh_eq_sinh_div_cosh] at h₁
    have hx := sinh_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp h₁).resolve_left hd')).resolve_right
      (cosh_pos _).ne')
    apply (h.monotone hi hb).injOn hu (Ioo_subset_Icc_self ht)
    rw [he,oriented,hx,mul_zero]
  rintro rfl
  exact hh

end Travel

end
end Tidal.Transits
