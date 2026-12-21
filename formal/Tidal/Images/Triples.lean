import Tidal.Images.Windows
import Tidal.Images.Infinity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

open Turn Tidal.Frame Tidal.Data Pulse Tides Residue Passage Panorama
open Zoom (Side)
variable {γ : ℝ → ℝ} {δ t : ℝ} {p : ℕ → ℕ}

theorem integrated (h : Transits.Path a.o γ δ) (ha : Tail a.o C)
    (hp : Tendsto p atTop atTop) (ht : Tendsto (Q a ∘ p) atTop (𝓝 x)) :
    Tendsto (fun i => Passage.measured a (p i) γ) atTop (𝓝 (Passage.integral x)) := by
  have hh := ((h.integrated a rfl ha).comp hp).add (logarithm.continuousAt.tendsto.comp ht)
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel ..

theorem uniformly (ha : Controlled a C) (h : Transits.Path a.o γ δ)
    (hr : Latitude.Accurate a r) :
    Tendsto (fun i => dist (triple a γ i) (curve (r i))) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun _ hε => (synchronous ha h hr hε).mono fun _ hi => by
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]

theorem follows (ha : Controlled a C) (h : Transits.Path a.o γ δ)
    (hr : Latitude.Accurate a r) (u v : ℝ) :
    Tracks r (triple a γ) curve u v := by
  intro x _ p hp ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := continuous.continuousAt.tendsto.comp ht
  filter_upwards [hp.eventually (synchronous ha h hr (half_pos hε)),
    Metric.tendsto_nhds.mp hc _ (half_pos hε)] with i hi hh
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hi hh).trans_eq (add_halves _))

theorem law {J : ℕ → ℕ} (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hx : Generic.Standard x) (h : Transits.Path a.o γ δ) (hr : Latitude.Accurate a r)
    (hu : 1 ≤ u) (hv : u < v) (hB : Bin u v B) {F : Triple → ℝ} (hF : Continuous F) :
    Tendsto (mean r B (F ∘ triple a γ)) atTop
      (𝓝 ((∫ y in u..v, F (curve y)/y)/(log v-log u))) :=
  (follows ha h hr u v).law continuous.continuousOn
    (records hc ha.tail hx hr.faithful) hu hv hB hF

end
end Tidal.Images
