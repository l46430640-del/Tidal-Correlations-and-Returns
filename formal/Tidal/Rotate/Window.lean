import Tidal.Rotate.Peak

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

variable {M ε δ η : ℝ}

theorem at_offset {d : Chart} (ht : d.o.a ≤ d.t)
    (ha : 8*|d.o.s d.t| ≤ log (d.o.amp d.t)) :
    d.wall ≤ exp (-(3*|d.o.s d.t|)) := by
  have hp := d.o.rpos ht
  have hh := d.o.hpos ht
  have he : √(d.o.amp d.t) ≤ d.H/d.R := by
    rw [sqrt_le_iff,Orbit.amp,div_pow,Chart.R,Chart.H]
    exact ⟨by positivity,div_le_div_of_nonneg_right (d.o.e_lt ht).le (by positivity)⟩
  have hm : d.R/d.H ≤ exp (-(4*|d.o.s d.t|)) := by
    rw [exp_neg,← inv_div]
    apply (inv_le_inv₀ (div_pos hh hp) (exp_pos _)).mpr
    apply le_trans _ he
    rw [← le_log_iff_exp_le (sqrt_pos.mpr (d.o.amp_pos ht)),log_sqrt (d.o.amp_pos ht).le]
    linarith only [ha]
  have hu : cosh (d.o.s d.t) ≤ exp |d.o.s d.t| := by
    rw [← cosh_abs (d.o.s d.t),← cosh_add_sinh]
    exact le_add_of_nonneg_right (sinh_nonneg_iff.mpr (abs_nonneg _))
  rw [Chart.wall,mul_div_right_comm]
  exact (mul_le_mul hm hu (cosh_pos _).le (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)

theorem saturation (hd : 0 < δ) (hη : 0 < η) :
    ∀ᶠ x in atTop, ∀ (s θ q : ℝ), x = |s| → δ ≤ |sin θ| →
      (q = 1 ∨ q = -1) → q*s = |s| → |tilt s θ-q| < η ∧ |spin s θ| < η := by
  have hh := tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  rw [mul_zero] at hh
  filter_upwards [hh.eventually
    (gt_mem_nhds (mul_pos hd (lt_min hη (div_pos (sq_pos_of_pos hη) two_pos))))]
    with x hx s θ q he hθ hq hs
  have hf : |tilt s θ-q| < min η (η^2/2) := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [he] at hx
    exact ((mul_le_mul_of_nonneg_right hθ (abs_nonneg _)).trans (Pulse.rim hq hs)).trans_lt hx
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hf
  refine ⟨h1,lt_of_pow_lt_pow_left₀ 2 hη.le ?_⟩
  rw [sq_abs]
  rw [abs_lt] at h2
  rcases hq with rfl|rfl
  · linarith only [angle_unit s θ,h2.1,sq_nonneg (1-tilt s θ)]
  linarith only [angle_unit s θ,h2.2,sq_nonneg (1+tilt s θ)]

theorem at_end (o : Orbit) (hd : 0 < δ) (hM : 0 ≤ M) (p : List Dir) (hε : 0 < ε) :
    ∃ L, ∀ᶠ t in atTop, ∀ c θ h : ℝ, δ ≤ |sin θ| →
      L ≤ |o.s t| → 8*|o.s t| ≤ log (o.amp t) → (h = 1 ∨ h = -1) →
      h*o.s t = |o.s t| →
      let d := Chart.mk o c t θ
      ∃ g : Rotation, Exact d g h 0 ∧ g.close d M ε p := by
  obtain ⟨η,hη,hs⟩ := neighborhoods o hM p hε
  have hm := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
    (by norm_num : (0:ℝ)<3))).eventually (gt_mem_nhds hη)
  obtain ⟨L,hL⟩ := (hm.and (saturation hd hη)).exists_forall_of_atTop
  refine ⟨L,?_⟩
  filter_upwards [hs,eventually_ge_atTop o.a] with t ht ha c θ h hθ hl he hh hv
  let d := Chart.mk o c t θ
  obtain ⟨h₁,h₂⟩ := hL _ hl
  obtain ⟨hu,hz⟩ := h₂ _ _ _ rfl hθ hh hv
  have hi : h^2+(0:ℝ)^2 = 1 := by rcases hh with rfl|rfl <;> norm_num
  have hg : d.gap h 0 < η := by
    rw [Chart.gap,sub_zero]
    exact max_lt ((at_offset (d:=d) ha he).trans_lt h₁) (max_lt hu hz)
  obtain ⟨⟨g,hg'⟩,hf⟩ := ht c θ _ _ hi hg
  exact ⟨g,hg',hf g hg'⟩

end
end Tidal.Zoom
