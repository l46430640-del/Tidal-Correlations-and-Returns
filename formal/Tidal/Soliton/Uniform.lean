import Tidal.Soliton.Limits
import Tidal.Strip.Log
import Tidal.Strip.Conserved

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {v : α × ℝ → X → ℂ} {s : Scale α} {a : α → ℝ}

theorem thin (hf : Control B R f) : ∀ᶠ z in (B.space X).l, Thin (f z.1 z.2) := by
  filter_upwards [hf.tame.variation (-1),Scale.lift X ((B.scale.shrinks zero_lt_one).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))),Scale.lift X (Scale.zero_mem hf.reg.real)]
    with z hv hn hr
  have h := (Complex.abs_im_le_norm _).trans (hv.trans hn)
  rwa [Complex.sub_im,hr R.zero_mem,sub_zero] at h

theorem roof_control (hf : Control B R f) : Control B R (fun z x => roof (f z x)) := by
  refine ⟨(hf.reg.exp.add hf.reg.neg.exp).log ((thin hf).mono fun _ h => h.den_pos),?_⟩
  obtain ⟨k,hk⟩ := hf.size.pair (Bounds.Bounded.const _ 1)
  refine ⟨k+1,?_⟩
  filter_upwards [hk,(B.space X).absorb 2 k,thin hf] with z hz h₂ ht
  have he := hz.2
  rw [norm_one] at he
  exact ht.roof_bound.trans (by linarith [hz.1])

theorem tilt_control (hf : Control B R f) : Control B R (fun z x => tilt (f z x)) := by
  have hn := (thin hf).mono fun _ h => h.ne
  refine ⟨(hf.reg.exp.sub hf.reg.neg.exp).div (hf.reg.exp.add hf.reg.neg.exp) hn,?_⟩
  refine ⟨1,?_⟩
  filter_upwards [((B.space X).grows zero_lt_one).eventually (eventually_ge_atTop 2),thin hf]
    with z hz ht
  exact ht.tilt_bound.trans hz

theorem roof_time (hf : Control B R f) (ht : Time B f v) :
    Time B (fun z x => roof (f z x)) (fun z x => v z x * tilt (f z x)) := by
  filter_upwards [thin hf,ht] with z hz h
  exact hz.roof_rate h rfl

theorem tilt_time (hf : Control B R f) (ht : Time B f v) :
    Time B (fun z x => tilt (f z x)) (fun z x => v z x * (1 - tilt (f z x)^2)) := by
  filter_upwards [thin hf,ht] with z hz h
  exact hz.tilt_rate h rfl

end
end Tidal.Soliton
