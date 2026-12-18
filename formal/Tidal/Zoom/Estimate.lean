import Tidal.Zoom.Coordinates

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

/-! A pointwise test for smooth convergence on all fixed
expansion boxes. C is independent of the two transverse roots
and of their separation. -/

def error (d : Chart) (m : Profile) := ‖coords (d.field 0 0)-coords (seed m)‖

theorem error_eq (d : Chart) (m : Profile) (ht : d.o.a ≤ d.t) :
    ‖d.chart 0 0-model m 0 0‖ = error d m := by
  rw [d.center_eq ht,model_center]
  simp [error,center,pack,Prod.norm_def]

def reference (m : Profile) (i j : Axis) (u r : ℝ) := m.metric u r (unit i) (unit j)

theorem components (d : Chart) (m : Profile) (i j : Axis) :
    d.metric i j = read (component i j) d.chart ∧
    reference m i j = read (component i j) (model m) :=
  ⟨rfl,rfl⟩

theorem estimate {B : ℝ} (hB : 0 ≤ B) (i j : Axis) (p : List Dir) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : Chart) (m : Profile),
      d.o.a ≤ d.t → band B ⊆ d.domain → error d m*C < 1 →
      ∀ u ∈ band B, ∀ r ∈ band B,
        |partials p (d.metric i j) u r - partials p (reference m i j) u r| ≤ error d m*C := by
  obtain ⟨C,hc,hs⟩ := quantitative law hB (envelope B) (component_smooth i j) p
  refine ⟨C,hc,fun d m ht hd he => ?_⟩
  rw [← error_eq d m ht] at he ⊢
  rw [(components d m i j).1,(components d m i j).2]
  exact hs (x := d.chart) (y := model m) hd (d.solution ht) (homogeneous m) (bounded m hB) he

def Near (d : Chart) (m : Profile) (B ε : ℝ) (p : List Dir) :=
  band B ⊆ d.domain ∧
  ∀ i j, ∀ u ∈ band B, ∀ r ∈ band B,
    |partials p (d.metric i j) u r - partials p (reference m i j) u r| < ε

variable {ι : Type} {l : Filter ι} {d : ι → Chart} {m : ι → Profile}

theorem box (h : ∀ᶠ i in l, (d i).o.a ≤ (d i).t)
    (hd : Tendsto (fun i => ((d i).t-(d i).o.a)*(d i).H) l atTop)
    (he : Tendsto (fun i => error (d i) (m i)) l (𝓝 0))
    (B : ℝ) (hb : 0 ≤ B) (p : List Dir) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, Near (d i) (m i) B ε p := by
  have hs : ∀ᶠ i in l, band B ⊆ (d i).domain := by
    filter_upwards [h,hd.eventually (eventually_gt_atTop B)] with i hi hh u hu
    have hH := ((d i).positive hi).1
    change (d i).o.a < (d i).t+u/(d i).H
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ hH]
    linarith only [(abs_le.mp (show |u| ≤ B from hu)).1,hh]
  apply hs.and
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  obtain ⟨C,_,hC⟩ := estimate hb j k p
  have hg := he.mul_const C
  rw [zero_mul] at hg
  filter_upwards [h,hs,hg.eventually (gt_mem_nhds (lt_min one_pos hε))]
    with i hi ha hh u hu r hr
  exact (hC (d i) (m i) hi ha (lt_min_iff.mp hh).1 u hu r hr).trans_lt (lt_min_iff.mp hh).2

end
end Tidal.Zoom
