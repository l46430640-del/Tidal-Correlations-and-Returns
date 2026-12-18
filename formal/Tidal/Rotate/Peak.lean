import Tidal.Rotate.Boxes
import Tidal.Near.Side

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! Uniform convergence for arbitrary sequences of nonpolar
maxima. The rotation may vary from one passage to the next. -/

variable {M ε δ : ℝ}

theorem neighborhoods (o : Orbit) (hM : 0 ≤ M) (p : List Dir) (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ t in atTop, ∀ c θ h z : ℝ, h^2+z^2 = 1 →
      let d := Chart.mk o c t θ
      d.gap h z < η →
        (∃ g, Exact d g h z) ∧ (∀ g, Exact d g h z → g.close d M ε p) := by
  obtain ⟨D,hD,hd⟩ := constants hM p
  have hp := zero_lt_one.trans_le hD
  let τ := o.a+1
  have hτ : o.a < τ := lt_add_one _
  have ht := o.h_zero.const_mul 2
  rw [mul_zero] at ht
  refine ⟨min 1 ε/D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop o.a,ht.eventually (gt_mem_nhds (o.hpos hτ.le))]
    with t h₁ h₂ c θ h z hu d h₃
  refine ⟨exact_model (d := d) h₁ hu,fun g h => ?_⟩
  have hk := (mul_le_mul_of_nonneg_right h.bound hp.le).trans_lt ((lt_div_iff₀ hp).mp h₃)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hk
  obtain ⟨he,hf⟩ := hd d g τ h₁ hτ h₂ ha
  exact ⟨he,fun i j t ht r hr => (hf i j t ht r hr).trans_lt hb⟩

theorem at_maximum (o : Orbit) (hd : 0 < δ) (hM : 0 ≤ M) (p : List Dir) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ c θ : ℝ, δ ≤ |sin θ| → tilt (o.s t) θ = 0 →
      let d := Chart.mk o c t θ
      ∃ g : Rotation, Transition g.m d.incoming d.radius d.root (1-d.root) ∧
        Exact d g 0 (spin (o.s t) θ) ∧ g.close d M ε p := by
  obtain ⟨η,hη,hs⟩ := neighborhoods o hM p hε
  filter_upwards [hs,(ratio_zero o).eventually (gt_mem_nhds (mul_pos hη hd)),eventually_ge_atTop o.a]
    with t ht hr ha c θ hθ he
  let d := Chart.mk o c t θ
  have hz := angle_unit (o.s t) θ
  rw [he] at hz
  have hc : cosh (o.s t)*δ ≤ 1 := by
    have h := spin_le (o.s t) θ
    rw [spin,div_eq_mul_one_div,cone_inverse,he,zero_mul,sub_zero,abs_mul,
      abs_of_pos (cosh_pos _),mul_comm] at h
    exact (mul_le_mul_of_nonneg_left hθ (cosh_pos _).le).trans h
  have hv : d.wall < η := by
    rw [Chart.wall,mul_div_right_comm]
    have hh : d.R/d.H < η*δ := hr
    refine (mul_lt_mul_of_pos_right hh (cosh_pos _)).trans_le ?_
    rw [mul_assoc,mul_comm δ]
    exact mul_le_of_le_one_right hη.le hc
  have hgap : d.gap 0 (spin (o.s t) θ) < η := by
    simp [Chart.gap,d,he,hη,show (Chart.mk o c t θ).wall < η from hv]
  obtain ⟨⟨g,hg⟩,hf⟩ := ht c θ 0 _ hz hgap
  exact ⟨g,⟨d.shape ha,.inl hg.axis,hg.tilt⟩,hg,hf g hg⟩

end
end Tidal.Zoom
