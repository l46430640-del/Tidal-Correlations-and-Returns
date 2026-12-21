import Tidal.Panorama.Comparison
import Tidal.Panorama.Spin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

open Zoom (Dir partials band)

def Fits (d : Chart) (g : Rotation) (M ε : ℝ) (p : List Dir) : Prop :=
  band M ⊆ d.domain ∧
  ∀ j k, ∀ t ∈ band M, ∀ r ∈ band M,
    |partials p (d.metric j k) t r - partials p (g.componentAt j k) t r| ≤ ε

theorem uniform (a : Train) (hM : 0 ≤ M) (p : List Dir) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in atTop, ∀ t, Site a i t → ∀ c θ b : ℝ, b*D < 1 →
      ∀ g : Rotation, ‖(chartAt a c t θ).chart 0 0-g.model 0 0‖ ≤ b →
        Fits (chartAt a c t θ) g M (b*D) p := by
  obtain ⟨D,hD,hd⟩ := Zoom.constants hM p
  let τ := a.o.a+1
  have hτ : a.o.a < τ := lt_add_one _
  have ht := a.o.h_zero.const_mul 2
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (a.o.hpos hτ.le)))
  have he := (Orbit.sequence_atTop a.chain).comp (tendsto_sub_atTop_nat 1)
  refine ⟨D,hD,?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop T)] with i hi t f c θ b hb g hg
  have hv := mul_le_mul_of_nonneg_right hg (zero_le_one.trans hD)
  obtain ⟨hu,hw⟩ := hd (chartAt a c t θ) g τ f.active hτ
    (hT t (hi.trans (arc_slot f.arc).1)) (hv.trans_lt hb)
  exact ⟨hu,fun j k u hu r hr => (hw j k u hu r hr).trans hv⟩

/-- The same value of x works on every fixed box centered
anywhere in the growing passage, even through the flat limit. -/
theorem throughout (a : Train) (hM : 0 ≤ M) (p : List Dir) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (incoming a i) (outgoing a i),
      ∀ c θ x : ℝ, ∀ e : Estimate a i x,
      ∃ g : Rotation, g.m = profile a i e.large (angle_unit (a.o.s t) θ) ∧
        Fits (chartAt a c t θ) g M (small a i*C) p := by
  obtain ⟨D,hD,hd⟩ := uniform a hM p
  have hh := (small_limit a).mul_const (67*D)
  rw [zero_mul] at hh
  refine ⟨67*D,by linarith only [hD],?_⟩
  filter_upwards [bands a,hd,hh.eventually (gt_mem_nhds one_pos)] with i hi hfit hs t ht c θ x e
  have f := hi.between ht
  obtain ⟨g,hg,he⟩ := start f e (angle_unit (a.o.s t) θ) c θ
  simp only [defect,sub_self,abs_zero,max_self,add_zero] at he
  rw [show small a i*(67*D) = 67*small a i*D by ring] at hs ⊢
  exact ⟨g,hg,hfit t f c θ _ hs g he⟩

end
end Tidal.Panorama
