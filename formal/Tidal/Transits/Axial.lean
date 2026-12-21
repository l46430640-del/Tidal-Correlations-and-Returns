import Tidal.Transits.Crossings
import Tidal.Passage.Axial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}
open Sheets

open Passage

theorem gauge_zero : gauge a i γ t = 0 ↔ tilt (a.o.s t) (γ t) = 0 := by
  have hp : (origin a i).P ≠ 0 := abs_pos.mp (a.vpos i)
  have hh : 0 < (origin a i).H := (a.vpos i).trans (a.vlt i)
  simp [Pulse.gauge,Core.y,div_eq_zero_iff,hp,hh.ne']
  rfl

theorem peak_iff (h : Peak a i u θ) (ht : t ∈ arc a i) :
    Peak a i t θ ↔ tilt (a.o.s t) θ = 0 := by
  refine ⟨fun hh => hh.tilt_zero,fun hh => ?_⟩
  rw [(Taub.shifted h.away _).2.1,tanh_eq_sinh_div_cosh] at hh
  have hξ := sinh_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (cosh_pos _).ne')
  have hu : t = u := (Surge.sweep a i).injOn ht h.arc
    (congrArg (dir a i*·) (add_right_cancel (hξ.trans h.middle.symm)))
  exact hu.symm ▸ h

namespace Span
variable (h : Span a i γ δ)
include h

theorem forward (ht : t ∈ arc a i) (hu : u ∈ arc a i) (he : t < u)
    (hs : 0 ≤ gauge a i γ t) : 0 < gauge a i γ u := by
  obtain ⟨v,_,hv,hh⟩ := h.connect ht hu
  unfold Pulse.gauge body at hs ⊢
  have hm := hh.strip.lower.forward ht hu he
  simp only [Pulse.gauge,body,line_origin,hv] at hm
  exact hm hs

theorem crossing_zero : ∃! t, t ∈ arc a i ∧ gauge a i γ t = 0 := by
  have he := (contains a i).1.trans (contains a i).2
  have hl : gauge a i γ (beginAt a i) < 0 :=
    h.test.left h.late _ (h.clear (left_mem_Icc.mpr he)).le
  have hr : 0 < gauge a i γ (crest a i) :=
    let hm := (still h.test (h.clear (right_mem_Icc.mpr he)).le).endpoints
    hm.2.1.trans hm.2.2.1
  have hc : ContinuousOn (gauge a i γ) (arc a i) := by
    intro t ht
    have hs := (a.o.flow t (active ht)).hs.continuousAt.continuousWithinAt (s := arc a i)
    have hc := continuous_cos.continuousAt.comp_continuousWithinAt (h.motion t ht)
    have ch := continuous_cosh.continuousAt.comp_continuousWithinAt hs
    have sh := continuous_sinh.continuousAt.comp_continuousWithinAt hs
    have hu := (sh.sub (hc.mul ch)).div (ch.sub (hc.mul sh)) (cone_pos (a.o.s t) (γ t)).ne'
    exact (hu.const_mul _).div_const _
  obtain ⟨t,ht,hh⟩ := intermediate_value_Icc he hc ⟨hl.le,hr.le⟩
  refine ⟨t,⟨ht,hh⟩,fun u hu => ?_⟩
  exact le_antisymm (le_of_not_gt fun e => hu.2.not_gt (h.forward ht hu.1 e hh.ge))
    (le_of_not_gt fun e => hh.not_gt (h.forward hu.1 ht e hu.2.ge))

theorem before (hp : Peak a i t (γ t)) : t < hit a γ false i := by
  have hn := h.negative
  have hh : 0 < gauge a i γ (hit a γ false i) := by
    obtain ⟨_,_,_,_,hh⟩ := (still h.test (h.clear hn.1).le).at_pass hn.1 hn.2
    exact hh.1
  have hz : gauge a i γ t = 0 := gauge_zero.mpr hp.tilt_zero
  rcases lt_trichotomy t (hit a γ false i) with he|he|he
  · exact he
  · rw [he] at hz
    exact (hz.not_gt hh).elim
  exact (hz.not_gt (h.forward hn.1 hp.arc he hh.le)).elim

end Span

end
end Tidal.Transits
