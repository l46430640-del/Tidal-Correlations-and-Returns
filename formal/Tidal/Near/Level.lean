import Tidal.Zoom.Estimate
import Tidal.Taub.Kasner
import Tidal.Taub.Label
import Tidal.Instant.Interval

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! The oriented displacement is a coordinate on a complete sweep,
even before imposing typicality. -/

def coordinate (a : Train) (j : ℕ) (t : ℝ) := dir a j*a.o.s t

variable {a : Train} {j : ℕ} {t v : ℝ}

theorem abs_coordinate (a : Train) (j : ℕ) (t : ℝ) :
    |coordinate a j t| = |a.o.s t| := by
  rcases (orientation a j).1 with h|h <;> simp [coordinate,h]

theorem positive (ht : t ∈ Ioo (beginAt a j) (crest a j)) :
    0 < dir a j*a.o.p t := by
  by_cases hh : a.z j ≤ t
  · have h := oriented a j ⟨hh,ht.2.le.trans (top a j).1.2.le⟩
      (Ioo_subset_Icc_self (top a j).1) ht.2
    simpa only [(top a j).2,mul_zero] using h
  cases j with
  | zero => exact (hh (by simpa [beginAt] using ht.1.le)).elim
  | succ j =>
    rw [begin_succ] at ht
    have h := oriented a j (Ioo_subset_Icc_self (top a j).1)
      ⟨(top a j).1.1.le.trans ht.1.le,(le_of_not_ge hh)⟩ ht.1
    simpa only [Pulse.flip,neg_mul,(top a j).2,mul_zero,Left.neg_pos_iff] using h

theorem increasing (a : Train) (j : ℕ) : StrictMonoOn (coordinate a j) (arc a j) := by
  have hd (t) (ht : t ∈ arc a j) : HasDerivAt (coordinate a j) (dir a j*a.o.p t) t :=
    (a.o.flow t (active ht)).hs.const_mul _
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact fun x hx => (hd x (Ioo_subset_Icc_self hx)).deriv.symm ▸ positive hx

theorem range {C : ℝ} (h : Controlled a C) (hj : 0 < j) :
    coordinate a j (beginAt a j) ≤ -a.T (j-1)/2 ∧
    a.T (j-1)/2 ≤ coordinate a j (crest a j) := by
  constructor
  · cases j with
    | zero => omega
    | succ j =>
      rw [coordinate,begin_succ,Pulse.flip,neg_mul,
        along (Ioo_subset_Icc_self (top a j).1 : crest a j ∈ leg a j),Nat.succ_sub_one]
      linarith only [crest_high h.late j]
  rw [coordinate,along (Ioo_subset_Icc_self (top a j).1 : crest a j ∈ leg a j)]
  exact (div_le_div_of_nonneg_right (a.time_mono.monotone (Nat.sub_le ..)) two_pos.le).trans
    (crest_high h.late j)

theorem exists_level {C : ℝ} (h : Controlled a C) (hj : 0 < j) (hv : |v| ≤ a.T (j-1)/2) :
    ∃! t, t ∈ arc a j ∧ coordinate a j t = v := by
  obtain ⟨hl,hr⟩ := range h hj
  have hc : ContinuousOn (coordinate a j) (arc a j) :=
    fun t ht => ((a.o.flow t (active ht)).hs.const_mul _).continuousAt.continuousWithinAt
  have he := contains a j
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (he.1.trans he.2) hc
    (show v ∈ Icc _ _ from ⟨by linarith only [hl,(abs_le.mp hv).1],
      (abs_le.mp hv).2.trans hr⟩)
  exact ⟨u,⟨hu,he⟩,fun _ hh => (increasing a j).injOn hh.1 hu (hh.2.trans he.symm)⟩

def level (a : Train) (j : ℕ) (v : ℝ) : ℝ :=
  if h : ∃ t, t ∈ arc a j ∧ coordinate a j t = v then h.choose else a.z j

theorem at_level {C : ℝ} (h : Controlled a C) (hj : 0 < j) (hv : |v| ≤ a.T (j-1)/2) :
    level a j v ∈ arc a j ∧ coordinate a j (level a j v) = v := by
  have he := (exists_level h hj hv).exists
  rw [level,dif_pos he]
  exact he.choose_spec

end
end Tidal.Zoom
