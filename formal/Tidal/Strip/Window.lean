import Tidal.Strip.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {a b : α → ℝ} {γ : ℝ} {u : α → X → ℂ}

/-- An endpoint comparable with all times in the band. -/
structure Window (B : Band α) (b : α → ℝ) : Prop where
  last : ∀ᶠ i in B.base.l, IsGreatest (B.times i) (b i)
  size : Bounds.Bounded B.base b
  ratio : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in B.scale.l, b z.1 ≤ c * z.2

def factorAt (b : α → ℝ) (γ : ℝ) (i : α) := Complex.exp (-(γ:ℂ) * b i)

namespace Window
variable (w : Window B b)
include w

theorem mem : ∀ᶠ i in B.base.l, b i ∈ B.times i := w.last.mono fun _ hb => hb.1

theorem late : Late B.base b := B.late.pull (Band.at_time w.mem)

theorem upper : ∀ᶠ z in B.scale.l, z.2 ≤ b z.1 :=
  during.mpr (w.last.mono fun _ hb _ ht => hb.2 ht)

theorem bound : Bounds.Bounded B.scale Prod.snd := by
  apply (w.size.pull B.fst).mono
  filter_upwards [w.upper,B.late.top.eventually (eventually_ge_atTop 0)] with z hz ht
  rw [Real.norm_of_nonneg ht, Real.norm_of_nonneg (ht.trans hz)]
  exact hz

theorem weight (hg : 0 < γ) : Weight B R (factorAt b γ) := by
  refine ⟨fun _ => Complex.exp_ne_zero _,?_⟩
  apply Fast.exp ((Regular.const (c := -(γ:ℂ)) (by simp)).mul
    (Control.base (B := B) (R := R) (Datum.fixed w.size)).reg) hg
  filter_upwards [Scale.lift X w.upper] with z hz
  simp only [Complex.neg_re,Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.ofReal_re,neg_zero,zero_mul,sub_zero]
  exact mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hg.le)

theorem extend (hu : Datum B.base R u) (hs : Rapid B.base b u) :
    Fast B R (fun z => u z.1) := by
  obtain ⟨c,hc,h⟩ := (hs.pull B.fst).size
  refine ⟨hu.mild.1,c,hc,?_⟩
  filter_upwards [h,Scale.lift X w.upper] with z hz he
  exact hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hc.le)))

theorem amplify (hf : Fast B R f) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Fast B R
      (fun z x => f z x / factorAt b γ z.1 ^ 3) := by
  obtain ⟨c,hc,hs⟩ := hf.2
  obtain ⟨C,hC,hb⟩ := w.ratio
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < c / (6*C) by positivity))] with γ hγ hγ'
  have hg : 0 < γ := hγ
  have hgc := (lt_div_iff₀ (show 0 < 6*C by positivity)).mp hγ'
  have hw : Weight B R (factorAt b γ) := w.weight hg
  refine ⟨hf.1.div (hw.fast.1.pow 3) (.of_forall fun _ => pow_ne_zero _ (hw.ne _)),
    c/2,half_pos hc,?_⟩
  filter_upwards [hs,Scale.lift X hb,B.large X 0] with z hz hratio ht
  rw [norm_div,norm_pow,factorAt,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  rw [div_le_iff₀ (by positivity),← Real.exp_nat_mul,← Real.exp_add]
  refine hz.trans (Real.exp_le_exp.mpr ?_)
  norm_num
  linarith [mul_le_mul_of_nonneg_left hratio hg.le,mul_le_mul_of_nonneg_right hgc.le ht]

end Window

end
end Tidal.Strip
