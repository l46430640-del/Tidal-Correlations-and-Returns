import Tidal.Zoom.Period

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Axis

def Separate (ρ : ℝ) (v w : Axis → ℝ) : Prop :=
  v O = w O ∧
  (v B = w B ∨ ρ ≤ |v B-w B|) ∧
  (v B = w B → (v X = w X ∧ v Y = w Y) ∨ ρ ≤ |v X-w X| + |v Y-w Y|)

namespace Chart
variable {d : Chart} {v w : Axis → ℝ} {M ρ : ℝ}

theorem embeds (ht : d.o.a ≤ d.t)
    (hu : d.R/d.H*(2*M) < ρ)
    (hk : (d.k₁+(|d.Q|+1)*d.k₂)*(2*M) < ρ)
    (hv : ∀ i, |v i| ≤ M) (hw : ∀ i, |w i| ≤ M)
    (h : Separate ρ (d.place v) (d.place w)) : v = w := by
  have hb (i) : |v i-w i| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hv i,hw i])
  obtain ⟨hh,hr,_,_,h1,h2⟩ := d.positive ht
  have he := h.2.1.resolve_right (by
    simp only [place,angle,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (div_pos hr hh)]
    exact ((mul_le_mul_of_nonneg_left (hb B) (div_pos hr hh).le).trans_lt hu).not_ge)
  have he' : d.angle (v B) = d.angle (w B) := he
  have hy := mul_le_mul_of_nonneg_left (hb Y) h2.le
  have hx := mul_le_mul_of_nonneg_left (hb X) h1.le
  have hk' : |d.k₁*(v X-w X)-d.Q*(d.k₂*(v Y-w Y))| + |d.k₂*(v Y-w Y)| < ρ := by
    apply lt_of_le_of_lt _ hk
    refine (add_le_add_left (abs_sub ..) _).trans ?_
    simp only [abs_mul,abs_of_pos h1,abs_of_pos h2]
    linarith only [hx,hy,mul_le_mul_of_nonneg_left hy (abs_nonneg d.Q)]
  have ho := (h.2.2 he).resolve_right (by
    simp only [place,he',sub_sub_sub_cancel_right]
    rw [sub_sub_sub_comm,← mul_sub,← mul_sub,← mul_sub]
    exact hk'.not_ge)
  exact (d.coordinates ht).1.injective (by
    funext i
    cases i
    · exact h.1
    · exact ho.1
    · exact ho.2
    exact he)

theorem periods (o : Orbit) (c : ℝ) (hM : 0 ≤ M) (hp : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ θ v w, (∀ i, |v i| ≤ M) → (∀ i, |w i| ≤ M) →
      Separate ρ ((Chart.mk o c t θ).place v) ((Chart.mk o c t θ).place w) → v = w := by
  have hu := (ratio_zero o).mul_const (2*M)
  rw [zero_mul] at hu
  have hR : Tendsto o.R atTop (𝓝 0) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp o.T_atTop).congr'
      ((eventually_ge_atTop o.a).mono fun _ ht => o.area_eq ht)
  have hk := hR.const_mul (3*o.h o.a+(|c|+3*o.h o.a+1))
  have hl := hk.mul_const (2*M)
  rw [mul_zero,zero_mul] at hl
  filter_upwards [eventually_ge_atTop o.a,o.amplitude.eventually (eventually_ge_atTop 1),
    hu.eventually (gt_mem_nhds hp),hl.eventually (gt_mem_nhds hp)] with t ht ha ht' hk' θ
  let d := Chart.mk o c t θ
  obtain ⟨h1,h2,hq⟩ := d.sizes ht ha
  intro v w
  refine embeds (d := d) ht ht' (lt_of_le_of_lt ?_ hk')
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm := mul_le_mul (add_le_add_left hq 1) h2 (d.positive ht).2.2.2.2.2.le
    (by have := o.hpos (t := o.a) le_rfl; dsimp [d]; positivity)
  have hv := mul_le_mul_of_nonneg_left (o.h_le le_rfl ht) (mul_pos (by norm_num : (0:ℝ)<3) (o.rpos ht)).le
  change d.k₁+(|d.Q|+1)*d.k₂ ≤ _
  have hh : d.k₁ ≤ 3*o.R t*o.h o.a := h1.trans hv
  change (|d.Q|+1)*d.k₂ ≤ (|c|+3*o.h o.a+1)*o.R t at hm
  linarith only [hh,hm]

end Chart

end
end Tidal.Zoom
