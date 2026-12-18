import Tidal.Rotate.Reach

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! No genericity assumption on the orbit, and no hypothesis on
the axis of the twist. The only small term needed to approximate
a box by a homogeneous vacuum metric is R cosh(s) / H at its center. -/

namespace Rotation

def componentAt (g : Rotation) (i j : Axis) (t r : ℝ) :=
  g.metric t r (Zoom.unit i) (Zoom.unit j)

theorem read_eq (g : Rotation) (i j : Axis) :
    read (component i j) g.model = g.componentAt i j := by
  funext t r
  exact g.gram t r _ _

def close (g : Rotation) (d : Chart) (M ε : ℝ) (p : List Dir) :=
  band M ⊆ d.domain ∧ ∀ i j, ∀ t ∈ band M, ∀ r ∈ band M,
    |partials p (d.metric i j) t r - partials p (g.componentAt i j) t r| < ε

variable {M : ℝ}

theorem estimate (hM : 0 ≤ M) (p : List Dir) (i j : Axis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : Chart) (g : Rotation) (τ : ℝ),
      d.o.a ≤ d.t → d.o.a < τ → 2*d.H < d.o.h τ →
      ‖d.chart 0 0-g.model 0 0‖*C < 1 →
      band M ⊆ d.domain ∧ ∀ t ∈ band M, ∀ r ∈ band M,
        |partials p (d.metric i j) t r - partials p (g.componentAt i j) t r| ≤
          ‖d.chart 0 0-g.model 0 0‖*C := by
  obtain ⟨D,hD,hd⟩ := reach hM
  obtain ⟨C,_,hc⟩ := quantitative law hM (envelope M) (component_smooth i j) p
  refine ⟨max D C,le_max_of_le_left hD,?_⟩
  intro d g τ ht hτ hh he
  have hp := hd d g τ ht hτ hh
    ((mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _)).trans_lt he)
  have hl := mul_le_mul_of_nonneg_left (le_max_right D C) (norm_nonneg (d.chart 0 0-g.model 0 0))
  refine ⟨hp,fun t ht' r hr => ?_⟩
  rw [(components d g.m i j).1,← g.read_eq]
  exact (hc hp (d.solution ht) g.homogeneous (g.bounded hM)
    (hl.trans_lt he) t ht' r hr).trans hl

variable {ι : Type} {l : Filter ι} {d : ι → Chart} {g : ι → Rotation}

theorem smooth_limit (h : ∀ᶠ i in l, (d i).o.a ≤ (d i).t ∧
      ∃ τ, (d i).o.a < τ ∧ 2*(d i).H < (d i).o.h τ)
    (he : Tendsto (fun i => ‖(d i).chart 0 0-(g i).model 0 0‖) l (𝓝 0))
    (hM : 0 ≤ M) (p : List Dir) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (g i).close (d i) M ε p := by
  have ha : ∀ᶠ i in l, ∀ j k, band M ⊆ (d i).domain ∧ ∀ t ∈ band M, ∀ r ∈ band M,
      |partials p ((d i).metric j k) t r - partials p ((g i).componentAt j k) t r| < ε := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    obtain ⟨C,_,hc⟩ := estimate hM p j k
    have hg := he.mul_const C
    rw [zero_mul] at hg
    filter_upwards [h,hg.eventually (gt_mem_nhds (lt_min one_pos hε))] with i hi hh
    obtain ⟨ht,τ,hτ,hu⟩ := hi
    obtain ⟨hv,hw⟩ := lt_min_iff.mp hh
    obtain ⟨ha,hb⟩ := hc (d i) (g i) τ ht hτ hu hv
    exact ⟨ha,fun t ht r hr => (hb t ht r hr).trans_lt hw⟩
  exact ha.mono fun _ hh => ⟨(hh .O .O).1,fun i j => (hh i j).2⟩

end Rotation

end
end Tidal.Zoom
