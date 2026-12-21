import Tidal.Images.Curve
import Tidal.Prism.Departure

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


/-- A bounded parameter for the entire response, including arbitrarily
large Kasner parameters. -/
theorem reciprocal (hx : 0 < x) : curve (1/x) = curve x := by
  rw [curve,curve]
  have h₁ : Ranks.Kasner (1/x) = Ranks.Kasner x := by
    unfold Ranks.Kasner
    field_simp
    ring
  have h₂ : Ranks.Kasner (1/x-1) = Ranks.Kasner (x-1) := by
    unfold Ranks.Kasner
    field_simp
    ring
  have h₃ : Passage.integral (1/x) = Passage.integral x := by
    unfold Passage.integral
    congr 1
    field_simp
    ring
  rw [h₁,h₂,h₃]

theorem compress (hu : 1 ≤ u) (hv : 1 ≤ v) :
    dist (1/u) (1/v) ≤ dist u v := by
  have hp := zero_lt_one.trans_le hu
  have hq := zero_lt_one.trans_le hv
  rw [Real.dist_eq,Real.dist_eq,one_div,one_div,inv_sub_inv hp.ne' hq.ne',
    abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm v,div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hu hv)

theorem nearby (ha : Controlled a C) (hr : Latitude.Accurate a r) (hε : 0 < ε) :
    ∀ᶠ i in atTop, dist (curve (Passage.Q a i)) (curve (r i)) < ε := by
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (show ContinuousOn curve (Icc (0:ℝ) 1) from continuous.continuousOn)) ε hε
  have he := (radial ha).limit.sub hr.limit
  simp only [sub_sub_sub_cancel_right,sub_zero] at he
  have hu {y : ℝ} (hy : 1 < y) : 1/y ∈ Icc (0:ℝ) 1 :=
    ⟨(Panorama.range hy).1.le,(Panorama.range hy).2.le⟩
  filter_upwards [hr.positive ha,he.norm.eventually_lt_const (by simpa using hη)]
    with i hi hs
  rw [← reciprocal (zero_lt_one.trans (high a i)),← reciprocal (zero_lt_one.trans hi)]
  exact hh _ (hu (high a i)) _ (hu hi)
    ((compress (high a i).le hi.le).trans_lt (by rwa [dist_eq_norm_sub]))

theorem edge_error (ha : Controlled a C) (h : Transits.Path a.o γ δ) (s : Side) :
    Tendsto (fun i => sensor a γ s i - (Ranks.Kasner (s.target (Passage.Q a i)):ℂ))
      atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := Prism.departure ha h.margin
  have he := (Panorama.tends a δ).const_mul K
  rw [mul_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [hk,Transits.tail a h.away,bands a] with i hi ht hb
  have hs := (hi _ _ (ht _ (edge hb s).1.arc) (Panorama.crossing a i) s).1
  rw [parameter_eq] at hs
  exact hs

theorem synchronous (ha : Controlled a C) (h : Transits.Path a.o γ δ)
    (hr : Latitude.Accurate a r) (hε : 0 < ε) :
    ∀ᶠ i in atTop, dist (triple a γ i) (curve (r i)) < ε := by
  have he : Tendsto (fun i => triple a γ i - curve (Passage.Q a i)) atTop (𝓝 0) :=
    (edge_error ha h .incoming).prodMk_nhds ((edge_error ha h .outgoing).prodMk_nhds
      (h.integrated a rfl ha.tail))
  have hg := he.norm
  rw [norm_zero] at hg
  filter_upwards [hg.eventually_lt_const (half_pos hε),nearby ha hr (half_pos hε)] with i hi hh
  rw [← dist_eq_norm_sub] at hi
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hi hh).trans_eq (add_halves _))

end
end Tidal.Images
