import Tidal.Strip.Taylor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}

/-- One radius and one growth bound throughout a time interval. -/
structure Control (B : Band α) (R : Submodule ℝ X) (f : α × ℝ → X → ℂ) : Prop where
  reg : Regular B R f
  size : Bounds.Bounded (B.space X) (fun z => f z.1 z.2)

namespace Control

theorem tame (hf : Control B R f) : Tame B.scale f := ⟨hf.reg.diff,hf.size⟩

theorem mild (hf : Control B R f) : Mild B R f := .of_bound hf.reg hf.size

theorem datum (hf : Control B R f) : Datum B.scale R f := ⟨hf.tame,hf.reg.real⟩

theorem at_time {a : α → ℝ} (hf : Control B R f)
    (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Datum B.base R (fun i => f (i,a i)) := hf.datum.pull (Band.at_time ha)

theorem spatial [FiniteDimensional ℂ X] (hf : Control B R f) (he : e ∈ R) :
    Control B R (fun z => Jets.D e (f z)) :=
  ⟨hf.reg.spatial he,(hf.tame.spatial e).size⟩

theorem base {u : α → X → ℂ} (hu : Datum B.base R u) :
    Control B R (fun z => u z.1) := ⟨hu.mild.1,(hu.tame.pull B.fst).size⟩

theorem const {c : ℂ} (hc : c.im = 0) : Control B R (fun _ _ => c) :=
  ⟨.const hc,.const _ c⟩

theorem time (h : Bounds.Bounded B.scale Prod.snd) :
    Control B R (fun z _ => (z.2:ℂ)) := by
  obtain ⟨k,hk⟩ := h.pull (B.scale.fst X)
  exact ⟨.time,k,hk.mono fun _ hi => by rwa [Complex.norm_real]⟩

theorem neg (hf : Control B R f) : Control B R (fun z x => -f z x) :=
  ⟨hf.reg.neg,hf.size.neg⟩

theorem add (hf : Control B R f) (hg : Control B R g) :
    Control B R (fun z x => f z x + g z x) :=
  ⟨hf.reg.add hg.reg,hf.size.add hg.size⟩

theorem sub (hf : Control B R f) (hg : Control B R g) :
    Control B R (fun z x => f z x - g z x) :=
  ⟨hf.reg.sub hg.reg,hf.size.sub hg.size⟩

theorem mul (hf : Control B R f) (hg : Control B R g) :
    Control B R (fun z x => f z x * g z x) :=
  ⟨hf.reg.mul hg.reg,hf.size.mul hg.size⟩

theorem pow (hf : Control B R f) (n : ℕ) :
    Control B R (fun z x => f z x ^ n) :=
  ⟨hf.reg.pow n,hf.size.pow n⟩

theorem inv (hf : Control B R f) (hn : Away B.scale (fun z => f z 0)) :
    Control B R (fun z x => (f z x)⁻¹) :=
  ⟨hf.reg.inv (hf.tame.apart hn).ne,(hf.tame.inv hn).size⟩

theorem quot (hf : Control B R f) (hg : Control B R g)
    (hn : Away B.scale (fun z => g z 0)) : Control B R (fun z x => f z x / g z x) :=
  ⟨hf.reg.div hg.reg (hg.tame.apart hn).ne,(hf.tame.div hg.tame hn).size⟩

theorem div (hf : Control B R f) {c : ℂ} (hc : c.im = 0) :
    Control B R (fun z x => f z x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul
    (Control.const (c := c⁻¹) (by simp [Complex.inv_im,hc]))

theorem point (hf : Control B R f) (he : ∀ z x, f z x = g z x) : Control B R g :=
  (funext fun z => funext (he z)) ▸ hf

end Control

theorem Fast.control (hf : Fast B R f) : Control B R f :=
  ⟨hf.1,hf.tame.size⟩

theorem Fast.exp_control (hf : Fast B R f) : Control B R (fun z x => Complex.exp (f z x)) := by
  refine ⟨hf.1.exp,(Bounds.Bounded.const _ (Complex.exp 1)).mono ?_⟩
  filter_upwards [hf.small zero_lt_one] with z hz
  rw [Complex.norm_exp,Complex.norm_exp,Complex.one_re]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz)

end
end Tidal.Strip
