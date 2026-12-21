import Tidal.Soliton.Orbit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}
variable {δ : ℝ}

def Parameters.outgoing (p : Parameters α X) (z : α × ℝ) (x : X) :=
  p.ell z.1 x + p.phase z x

def Parameters.after (p : Parameters α X) (i : Bool) (z : α × ℝ) (x : X) :=
  p.line i z x + Leg.flag i * p.phase z x

/-- Four affine inequalities on the real central trajectory. -/
def Clear (B : Band α) (i : Bool) (p : Parameters α X) (δ : ℝ) : Prop :=
  ∀ᶠ z in B.scale.l,
    (p.incoming z 0).re ≤ z.2 - δ*z.2 ∧ (p.outgoing z 0).re ≤ z.2 - δ*z.2 ∧
    (p.line i z 0).re ≤ -δ*z.2 ∧ (p.after i z 0).re ≤ -δ*z.2

theorem exp_small {f : α × ℝ → X → ℂ} (hf : Control B R f) (hδ : 0 < δ)
    (h : ∀ᶠ z in B.scale.l, (f z 0).re ≤ 1 - δ*z.2) :
    Fast B R (fun z x => Complex.exp (2*f z x)) := by
  apply Fast.exp ((Regular.const (c := 2) (by simp)).mul hf.reg) hδ
  filter_upwards [Scale.lift X h,hf.tame.variation 0,B.large X (4/δ)] with z hz he ht
  rw [Scale.zero] at he
  have hr := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at hr
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  linarith [(div_le_iff₀ hδ).mp ht]

omit [NormedSpace ℂ X] in
theorem height_le {z : α × ℝ} {x : X} {c : ℝ} (h : Thin (p.phase z x))
    (hi : (p.incoming z x).re ≤ c) (ho : (p.outgoing z x).re ≤ c) :
    (p.height z x).re ≤ 1 + c := by
  rw [Parameters.height,Complex.add_re]
  have h₁ := h.roof_upper
  have h₂ : (p.phase z x).re = (p.ell z.1 x).re - (p.incoming z x).re := Complex.sub_re _ _
  rw [Parameters.outgoing,Complex.add_re] at ho
  rcases le_total 0 (p.phase z x).re with hs | hs
  · rw [abs_of_nonneg hs] at h₁
    linarith
  · rw [abs_of_nonpos hs] at h₁
    linarith

omit [NormedSpace ℂ X] in
theorem twist_le {z : α × ℝ} {x : X} {c : ℝ} (h : Thin (p.phase z x))
    (hi : (p.line i z x).re ≤ c) (ho : (p.after i z x).re ≤ c) :
    (p.twist i z x).re ≤ 1 + c := by
  have h₁ := h.roof_upper
  have h₂ : (p.phase z x).re = (p.ell z.1 x).re - (p.incoming z x).re := Complex.sub_re _ _
  cases i
  · simp [Parameters.twist,Leg.flag]
    linarith
  · simp [Parameters.twist,Leg.flag,Parameters.height]
    simp [Parameters.after,Leg.flag] at ho
    rcases le_total 0 (p.phase z x).re with hs | hs
    · rw [abs_of_nonneg hs] at h₁
      linarith
    · rw [abs_of_nonpos hs] at h₁
      linarith

theorem Good.comparison [FiniteDimensional ℂ X] (q : Good B.base R p)
    (hT : Bounds.Bounded B.scale Prod.snd) (he : e ∈ R)
    (hδ : 0 < δ) (h : Clear B i p δ) : Leg.Comparison B R e i (p.profile i e) := by
  have hr := Scale.zero_mem (thin (q.phase hT))
  refine ⟨q.profile hT he i,q.length hT,q.density,q.nonzero hT i e,?_,?_,q.orbit hT he i⟩
  · have hf := (q.height hT).sub (Control.time hT)
    have hb : ∀ᶠ z in B.scale.l, (p.height z 0 - (z.2:ℂ)).re ≤ 1 - δ*z.2 := by
      filter_upwards [hr,h] with z hz hh
      rw [Complex.sub_re,Complex.ofReal_re]
      linarith [height_le hz hh.1 hh.2.1]
    apply (exp_small hf hδ hb).point
    intro z x
    simp only [Leg.inactive,Parameters.profile]
    congr 1
    ring
  · apply exp_small (q.twist hT i) hδ
    filter_upwards [hr,h] with z hz hh
    simpa only [neg_mul,sub_eq_add_neg] using twist_le hz hh.2.2.1 hh.2.2.2

end
end Tidal.Soliton
