import Tidal.MotionPeak.Cross

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {w : ℝ → ℝ} {B r y : ℝ}

def peak (a : Train) (γ : ℝ → ℝ) (i : ℕ) :=
  if h : ∃ t ∈ arc a i, IsMaxOn (length a.o γ) (arc a i) t then h.choose else a.z i

theorem inside (a : Train) (γ : ℝ → ℝ) (i : ℕ) : peak a γ i ∈ arc a i := by
  unfold peak
  split
  · rename_i h
    exact h.choose_spec.1
  exact contains ..

structure Summit (a : Train) (i : ℕ) (C t θ v : ℝ) : Prop extends Window a i t C where
  zero : signal (pose a.o t θ) v = 0
  speed : |v| ≤ 1

namespace Walk
variable (h : Walk a i C δ B γ w)
include h

theorem short_length (ht : t ∈ arc a i) (hc : ¬ middle a i t) : length a.o γ t < 1 := by
  obtain ⟨d,_,hb⟩ := h.bend _ ht
  have hu := h.point _ ht _ (h.off _ ht) _ _ (h.slow _ ht) hb
  rw [test,if_neg hc] at hu
  exact hu.1

theorem ends : length a.o γ (beginAt a i) < 1 ∧ length a.o γ (crest a i) < 1 := by
  have he := (contains a i).1.trans (contains a i).2
  have hl := (h.control.late.sizes (i-1)).1
  constructor
  · apply h.short_length (left_mem_Icc.mpr he)
    rw [middle,beginAt,if_neg h.complete]
    linarith only [hl,crest_high h.control.late (i-1)]
  apply h.short_length (right_mem_Icc.mpr he)
  unfold middle
  linarith only [hl,crest_high h.control.late i,a.time_mono.monotone (Nat.sub_le i 1)]

theorem global (ht : t ∈ arc a i) (hm : IsMaxOn (length a.o γ) (arc a i) t) :
    t ∈ Ioo (beginAt a i) (crest a i) ∧ IsLocalMax (length a.o γ) t := by
  have he : 1 ≤ length a.o γ t := by
    have hs : length a.o γ (a.z i) ≤ length a.o γ t := hm (contains a i)
    simpa only [length,U,root,cone,(a.chain i).left,cosh_zero,sinh_zero,mul_zero,sub_zero,
      sqrt_one,div_one] using hs
  have hu : t ∈ Ioo (beginAt a i) (crest a i) :=
    ⟨ht.1.lt_of_ne (fun e => (h.ends.1.trans_le he).ne (congrArg _ e)),
      ht.2.lt_of_ne (fun e => (h.ends.2.trans_le he).ne (congrArg _ e.symm))⟩
  exact ⟨hu,hm.isLocalMax (Icc_mem_nhds hu.1 hu.2)⟩

theorem selected : IsMaxOn (length a.o γ) (arc a i) (peak a γ i) := by
  have hc : ContinuousOn (length a.o γ) (arc a i) :=
    fun _ ht => (h.derivative ht).continuousAt.continuousWithinAt
  have hm : ∃ t ∈ arc a i, IsMaxOn (length a.o γ) (arc a i) t :=
    isCompact_Icc.exists_isMaxOn ⟨_,contains a i⟩ hc
  rw [peak,dif_pos hm]
  exact hm.choose_spec.2

theorem local_max : peak a γ i ∈ Ioo (beginAt a i) (crest a i) ∧
    IsLocalMax (length a.o γ) (peak a γ i) := h.global (inside ..) h.selected

theorem summit : let t := peak a γ i
    Summit a i C t (γ t) (w t) := by
  have ht := inside a γ i
  have hz := stationary (active ht) (h.track _ ht.1) h.local_max.2
  exact ⟨(h.crosses ht (h.interior ht h.local_max.2) hz).1,hz,h.slow _ ht⟩

theorem single (ht : t ∈ arc a i) : IsLocalMax (length a.o γ) t ↔ t = peak a γ i := by
  refine ⟨fun hm => ?_,fun he => he.symm ▸ h.local_max.2⟩
  exact h.unique ht (inside ..) (h.interior ht hm) h.summit.short
    (stationary (active ht) (h.track _ ht.1) hm) h.summit.zero

theorem strict (ht : t ∈ arc a i) (hn : t ≠ peak a γ i) :
    length a.o γ t < length a.o γ (peak a γ i) :=
  (h.selected ht).lt_of_ne fun he => hn ((h.single ht).mp
    (h.global ht (fun _ hu => (h.selected hu).trans_eq he.symm)).2)

end Walk

end
end Tidal.MotionPeak
