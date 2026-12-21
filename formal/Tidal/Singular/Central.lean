import Tidal.Singular.Terminal
import Tidal.Strip.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X} {δ : ℝ}

theorem close {f : α → X → ℂ} (hf : Tame s f) (hδ : 0 < δ) :
    ∀ᶠ z in (s.space X).l, |(f z.1 z.2).re - (f z.1 0).re| ≤ δ := by
  filter_upwards [hf.variation (-1),Scale.lift X ((s.shrinks zero_lt_one).eventually
    (ge_mem_nhds hδ))] with z hz h
  exact (Complex.abs_re_le_norm _).trans (hz.trans h)

/-- Only central inequalities are needed. The complex parameter disk
and the common exponential weight are selected afterwards. -/
structure Central (s : Scale α) (R : Submodule ℝ X) (p : EndData α X) (δ : ℝ) : Prop where
  late : Late s p.start
  size : Bounds.Bounded s p.start
  g : Datum s R p.g
  f : Datum s R p.f
  d : Datum s R p.d
  l : Datum s R p.l
  m : Datum s R p.m
  invn : Datum s R (fun i x => Complex.exp (-p.l i x))
  pos : 0 < δ
  gaps : ∀ᶠ i in s.l, 2 + δ ≤ (p.g i 0).re ∧
    δ*p.start i ≤ p.start i + (p.f i 0).re ∧ (p.d i 0).re ≤ -δ*p.start i

def rate (δ : ℝ) := min (δ/4) (1/4)

theorem Central.margins (h : Central s R p δ) : Margins s R p (rate δ) := by
  have hp := h.pos
  have hc : rate δ ≤ δ/4 := min_le_left _ _
  refine ⟨h.late,h.size,h.g,h.f,h.d,h.l,h.m,h.invn,
    lt_min (by positivity) (by norm_num),min_le_right _ _,?_⟩
  have ht : Tame s p.drift := by
    have hh := (h.g.tame.pow 2).mul (Tame.const s ((4:ℂ)⁻¹))
    unfold EndData.drift
    simpa only [div_eq_mul_inv] using (Tame.const s (1:ℂ)).sub hh
  have hv := half_pos hp
  filter_upwards [Scale.lift X h.gaps,Scale.lift X (h.late.top.eventually (eventually_ge_atTop 1)),
    Scale.lift X (Scale.zero_mem h.g.real), close h.g.tame hv,close ht hv,
    close h.f.tame hv, close h.d.tame hv] with z hz ha hr hg ht' hf hd
  obtain ⟨hg₀,hf₀,hd₀⟩ := hz
  have he : (p.drift z.1 0).re ≤ -δ := by
    have h₀ : (p.g z.1 0).im = 0 := hr R.zero_mem
    simp [EndData.drift,pow_two,h₀]
    nlinarith [sq_nonneg ((p.g z.1 0).re - 2)]
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ p.start z.1 by linarith)
  have h₂ := le_mul_of_one_le_right hp.le ha
  exact ⟨by linarith [(abs_le.mp hg).1],by linarith [(abs_le.mp ht').2],
    by linarith [(abs_le.mp hf).1],by linarith [(abs_le.mp hd).2]⟩

end
end Tidal.Singular
