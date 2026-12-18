import Tidal.Spectrum.Modes
import Tidal.Curvature.Cuts

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! For an arbitrary complex trace-free triple order the second,
first and third entries by increasing modulus. No choice of
branches, simplicity hypothesis or assumption on the phase is used. -/

variable {I J u v w : ℂ}

structure Sorted (I J u v w : ℂ) : Prop extends Split I J u v w where
  lower : ‖v‖ ≤ ‖u‖
  upper : ‖u‖ ≤ ‖w‖

theorem sorted (I J : ℂ) : ∃ u v w, Sorted I J u v w := by
  obtain ⟨u,v,w,h⟩ := split I J
  rcases le_total ‖v‖ ‖u‖ with h₁|h₁
  · rcases le_total ‖u‖ ‖w‖ with h₂|h₂
    · exact ⟨_,_,_,h,h₁,h₂⟩
    rcases le_total ‖v‖ ‖w‖ with h₃|h₃
    · exact ⟨_,_,_,h.flip.cycle,h₃,h₂⟩
    exact ⟨_,_,_,h.cycle,h₃,h₁⟩
  rcases le_total ‖v‖ ‖w‖ with h₂|h₂
  · exact ⟨_,_,_,h.cycle.flip,h₁,h₂⟩
  rcases le_total ‖u‖ ‖w‖ with h₃|h₃
  · exact ⟨_,_,_,h.cycle.cycle,h₃,h₂⟩
  exact ⟨_,_,_,h.flip,h₃,h₁⟩

def Outside (z : ℂ) := z.im = 0 ∧ (z.re < 0 ∨ 1 < z.re)

theorem Outside.ne {z : ℂ} (h : Outside z) : z ≠ 0 := by
  rintro rfl
  norm_num [Outside] at h

theorem collinear {z : ℂ} (hz : z.im = 0) : ¬ Outside (Cuts.S z) := by
  have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz]
  rw [he]
  have hd : 0 < 1+z.re*(1+z.re) := by nlinarith [sq_nonneg (2*z.re+1)]
  have hs : Cuts.S (z.re:ℂ) = (↑((27/4:ℝ)*((z.re*(1+z.re))^2/(1+z.re*(1+z.re))^3) : ℝ)) := by
    unfold Cuts.S Cuts.value
    push_cast
    rfl
  rw [hs]
  rintro ⟨_,h|h⟩
  · rw [Complex.ofReal_re] at h
    exact (not_lt_of_ge (by positivity)) h
  rw [Complex.ofReal_re,← mul_div_assoc,lt_div_iff₀ (by positivity)] at h
  linarith only [h,sq_nonneg ((z.re-1)*(z.re+2)*(2*z.re+1))]

theorem Split.index_eq (h : Split I J u v w) :
    Pencil.index I J = Cuts.traces u v w := by
  have h3 : u^3+v^3+w^3 = 3*J := by
    rw [← h.prod]
    linear_combination (u^2+v^2+w^2-u*v-v*w-w*u)*h.sum
  rw [Cuts.traces,h.square,h3,Pencil.index]
  ring

namespace Sorted
variable (h : Sorted I J u v w)
include h

theorem normalization (hv : 0 < ‖v‖) :
    let z := w/v
    u = -(1+z)*v ∧ Cuts.X z = (‖w‖/‖v‖)^2 ∧ Cuts.Y z = (‖u‖/‖v‖)^2 ∧
      I = v^2*(1+z*(1+z)) := by
  have hv' := norm_pos_iff.mp hv
  let z := w/v
  have he : z*v = w := div_mul_cancel₀ w hv'
  have hu : u = -(1+z)*v := by linear_combination h.sum+he
  refine ⟨hu,by rw [Cuts.X,Complex.normSq_eq_norm_sq,norm_div],?_,?_⟩
  · rw [Cuts.Y,Complex.normSq_eq_norm_sq,hu,norm_mul,norm_neg,mul_div_cancel_right₀ _ hv.ne']
  change I = v^2*(1+z*(1+z))
  rw [← h.pair,hu,← he]
  ring

theorem strict (ha : Outside (Pencil.index I J)) :
    0 < ‖v‖ ∧ ‖v‖ < ‖w‖ := by
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    apply ha.ne
    simp [Pencil.index,← h.prod]
  refine ⟨hv,(h.lower.trans h.upper).lt_of_ne ?_⟩
  intro he
  have hu : ‖u‖ = ‖v‖ := le_antisymm (h.upper.trans he.ge) h.lower
  obtain ⟨_,hx,hy,hi⟩ := h.normalization hv
  rw [hu,he,div_self (hv.trans_eq he).ne'] at hy
  rw [he,div_self (hv.trans_eq he).ne'] at hx
  have hd := Cuts.denom (w/v)
  rw [hx,hy] at hd
  have hz : 1+w/v*(1+w/v) = 0 := Complex.normSq_eq_zero.mp (show Cuts.D (w/v) = 0 by linarith)
  apply ha.ne
  simp [Pencil.index,hi,hz]

theorem ratios (hv : 0 < ‖v‖) (hw : ‖v‖ < ‖w‖) :
    let z := w/v
    Pencil.index I J = Cuts.S z ∧ Cuts.X z = (‖w‖/‖v‖)^2 ∧ 1 < Cuts.X z ∧
      (Cuts.Y z = Cuts.X z ↔ ‖u‖ = ‖w‖) ∧ (Cuts.Y z = 1 ↔ ‖u‖ = ‖v‖) := by
  obtain ⟨hu,hx,hy,_⟩ := h.normalization hv
  have hz : 1 < Cuts.X (w/v) := hx.symm ▸ one_lt_pow₀ ((one_lt_div hv).mpr hw)
    (by decide : 2 ≠ 0)
  refine ⟨?_,hx,hz,?_,?_⟩
  · rw [h.index_eq,hu]
    exact (congrArg (Cuts.traces _ v) (div_mul_cancel₀ w (norm_pos_iff.mp hv)).symm).trans
      (Cuts.normalize (norm_pos_iff.mp hv) hz)
  · rw [hy,hx,sq_eq_sq₀ (by positivity) (by positivity),div_left_inj' hv.ne']
  rw [hy,← one_pow 2 (M := ℝ),sq_eq_sq₀ (by positivity) zero_le_one,div_eq_one_iff_eq hv.ne']

theorem results (ha : Outside (Pencil.index I J)) :
    let q := ‖w‖/‖v‖
    0 < ‖v‖ ∧ 1 < q ∧
    (((Pencil.index I J).re < 0 ∧ ‖u‖ = ‖w‖ ∧ Pencil.index I J = ↑(Cuts.passage (q^2))) ∨
     (1 < (Pencil.index I J).re ∧ ‖u‖ = ‖v‖ ∧ q < 2 ∧ Pencil.index I J = ↑(Cuts.era (q^2)))) := by
  obtain ⟨hv,hw⟩ := h.strict ha
  obtain ⟨he,hx,hz,hs,ht⟩ := h.ratios hv hw
  have hq := (one_lt_div hv).mpr hw
  rw [he] at ha ⊢
  have hn : (w/v).im ≠ 0 := fun hg => collinear hg ha
  refine ⟨hv,hq,?_⟩
  rcases ha.2 with hl|hl
  · have hy := (Cuts.classify hz hn).1.mp ⟨ha.1,hl⟩
    exact .inl ⟨hl,hs.mp hy,by rw [Cuts.passage_value hz hy,hx]⟩
  have hy := (Cuts.classify hz hn).2.1.mp ⟨ha.1,hl⟩
  refine .inr ⟨hl,ht.mp hy,?_,by rw [Cuts.era_value hz hy,hx]⟩
  have hr := Cuts.era_range hn hy
  rw [hx] at hr
  nlinarith

theorem criterion :
    Outside (Pencil.index I J) ↔
      0 < ‖v‖ ∧ ‖v‖ < ‖w‖ ∧ (‖u‖ = ‖w‖ ∨ ‖u‖ = ‖v‖ ∧ ‖w‖ < 2*‖v‖) := by
  constructor
  · intro ha
    obtain ⟨hv,hq,hc⟩ := h.results ha
    refine ⟨hv,(one_lt_div hv).mp hq,?_⟩
    rcases hc with hc|hc
    · exact .inl hc.2.1
    exact .inr ⟨hc.2.1,(div_lt_iff₀ hv).mp hc.2.2.1⟩
  rintro ⟨hv,hw,hc⟩
  obtain ⟨he,hx,hz,hs,ht⟩ := h.ratios hv hw
  rw [he]
  rcases hc with hu|⟨hu,hg⟩
  · rw [Cuts.passage_value hz (hs.mpr hu)]
    have := sub_pos.mpr hz
    have := zero_lt_one.trans hz
    refine ⟨Complex.ofReal_im _,.inl ?_⟩
    rw [Complex.ofReal_re,Cuts.passage]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hb : Cuts.X (w/v) < 4 := by
    rw [hx]
    nlinarith [(div_lt_iff₀ hv).mpr hg,(one_lt_div hv).mpr hw]
  rw [Cuts.era_value hz (ht.mpr hu)]
  exact ⟨Complex.ofReal_im _,.inr (Cuts.cut_values hz hb).2.1⟩

end Sorted

end
end Tidal.Spectral
