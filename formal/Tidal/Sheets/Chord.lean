import Tidal.Sheets.Cross

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! In optical time the graphs have strictly spacelike chords,
including points arbitrarily far apart on the lifted circle. -/

structure Sweep (a : Train) (j : ℕ) (δ : ℝ) : Prop where
  checked : Verified a j δ
  tail : ∃ C, Tail a.o C
  late : budget a.o a.o.a < δ

variable {a : Train} {j : ℕ} {δ x y t u : ℝ} {b : Bool}

theorem Sweep.pos (h : Sweep a j δ) : 0 < δ :=
  (reach_pos _).trans h.late

theorem Sweep.margin (h : Sweep a j δ) (hx : 2*δ ≤ |sin x|) : δ ≤ |sin x| :=
  (show δ ≤ 2*δ by linarith [h.pos]).trans hx

variable (h : Sweep a j δ)
include h

theorem Sweep.unique (hx : 2*δ ≤ |sin x|) (ht : face a j b x t) (hu : face a j b y u)
    (hc : |x-y| ≤ |epoch a.o u-epoch a.o t|) : t = u := by
  obtain ⟨v,hv,he⟩ := join hc
  have hl : Through a j (line a.o t x v) δ := by
    refine ⟨h.checked,fun z hz => ⟨?_,v,hv,dline (active hz) _ _ _⟩⟩
    obtain ⟨_,hh⟩ := h.tail
    linarith only [hx,close hh (active ht.1) (active hz) x hv,h.late]
  exact uniq (b := b) hl (by rwa [line_origin]) (by rwa [he])

variable (p : present a j b)
include p

theorem Sweep.chord (hx : 2*δ ≤ |sin x|) (hy : 2*δ ≤ |sin y|) (he : x ≠ y) :
    |graph a j b y - graph a j b x| < |y-x| := by
  rw [abs_sub_comm y]
  by_contra! hle
  have ht := h.unique hx (occurrence h.checked p (h.margin hx))
    (occurrence h.checked p (h.margin hy)) hle
  rw [graph,graph,ht,sub_self,abs_zero] at hle
  exact (abs_pos.mpr (sub_ne_zero.mpr he)).not_ge hle

theorem Sweep.lipschitz : LipschitzOnWith 1 (graph a j b) {z | 2*δ ≤ |sin z|} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  by_cases he : y = x
  · simp [he]
  exact (h.chord p hy hx he).le

theorem Sweep.bounds (hx : 2*δ ≤ |sin x|) :
    graph a j b x ∈ Ioo (epoch a.o (beginAt a j)) (epoch a.o (crest a j)) := by
  have ht := interior h.checked p (h.margin hx)
  have hl := active (left_mem_Icc.mpr (ht.1.trans ht.2).le : beginAt a j ∈ arc a j)
  have hu := hl.trans ht.1.le
  exact ⟨strict_epoch _ hl hu ht.1,strict_epoch _ hu (hu.trans ht.2.le) ht.2⟩

end
end Tidal.Sheets
