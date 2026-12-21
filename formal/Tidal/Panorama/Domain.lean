import Tidal.Passage.Summit
import Tidal.Rotate.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

theorem distance (f : Band a i) :
    width a i ≤ (a.z i-a.o.a)*a.v i := by
  have hl := f.left.1.arc
  have hr := contains a i
  have ht : incoming a i < a.z i := Surge.oriented hl hr (by
    rw [f.edges.1,(a.chain i).left,mul_zero]
    exact neg_lt_zero.mpr f.wide)
  have hu : uIcc (incoming a i) (a.z i) ⊆ arc a i := uIcc_subset_Icc hl hr
  obtain ⟨b,hb,h⟩ := mean (t := incoming a i) (u := a.z i)
    fun t h => (a.o.flow t (active (hu h))).hs
  have he := congrArg abs h
  rw [(a.chain i).left,zero_sub,abs_neg,f.left.2,abs_neg,abs_dir,abs_of_pos f.wide,
    abs_mul,abs_of_pos (sub_pos.mpr ht)] at he
  exact he.trans_le (mul_le_mul (sub_le_sub_left f.left.1.active _)
    (speed_upper (hu hb)) (abs_nonneg _) (sub_nonneg.mpr (a.starts _)))

theorem duration (f : Band a i) (hd : 1 ≤ a.d i) (ht : t ∈ leg a i) :
    width a i/3 ≤ (t-a.o.a)*a.o.h t := by
  have ha := (a.starts i).trans ht.1
  have hh : a.v i ≤ 3*a.o.h t := by
    linarith only [(a.result i hd).1,a.vlt i,a.vlt (i+1),
      show a.H (i+1) ≤ a.o.h t from a.o.h_le ha ht.2]
  linarith only [distance f,mul_le_mul (sub_le_sub_right ht.1 a.o.a) hh (a.vpos i).le
    (sub_nonneg.mpr ha)]

theorem room (a : Train) : Tendsto (fun t => (t-a.o.a)*a.o.h t) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hd : Tendsto a.d atTop atTop := a.o.amplitude.comp (Orbit.sequence_atTop a.chain)
  have hh := (bands a).and ((hd.eventually (eventually_ge_atTop 1)).and
    (((tall a).atTop_div_const (by norm_num : (0:ℝ) < 3)).eventually (eventually_ge_atTop b)))
  filter_upwards [arc_late a hh,arc_late a ((tendsto_sub_atTop_nat 1).eventually hh),
    eventually_ge_atTop (a.z 0)] with t h h' ht
  obtain ⟨i,hi⟩ := cover ht
  rcases legs hi with h₁|h₁
  · obtain ⟨f,p,q⟩ := h' i hi
    exact q.trans (duration f p h₁)
  obtain ⟨f,p,q⟩ := h i hi
  exact q.trans (duration f p h₁)

theorem available (o : Orbit) (M : ℝ) : ∀ᶠ t in atTop, ∀ c θ : ℝ,
    Zoom.band M ⊆ (Chart.mk o c t θ).domain := by
  obtain ⟨a,rfl⟩ := arrangement o
  filter_upwards [eventually_ge_atTop a.o.a,(room a).eventually (eventually_gt_atTop M)]
    with t ht hh c θ u hu
  change a.o.a < t+u/a.o.h t
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (a.o.hpos ht)]
  linarith only [(abs_le.mp (show |u| ≤ M from hu)).1,hh]

end
end Tidal.Panorama
