import Tidal.Amplify.Rows

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Amplify
noncomputable section
open scoped NNReal

open Weighted Real AreaWave
open scoped ContDiff ENat
variable {U Z J C E w x : ℝ} {k : ℕ} {f g : Row}

set_option maxHeartbeats 650000 in
theorem Background.source (h : Background w k x C U Z J g) (hi : Input C U Z J E)
    (hd : Delta w k x E f g) (i : Fin 6) :
    Control w k x (src f i-src g i) (22*unitCost k C U Z J E) := by
  obtain ⟨hw,hy,hm,hn⟩ := h.pairs hd
  have hz := h.drift hd hi
  have ha := (hw.prod hi hw).add (hy.prod hi hy)
  have hb := (hm.prod hi hm).add (hn.prod hi hn)
  have he := (ha.add hb).scale (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at he
  have h₁ := ((h.twist hd hi hw).add (hm.prod hi hm)).sub (hn.prod hi hn)
  have h₂ := (h.twist hd hi hy).sub (hy.diff.mono (hi.linear k))
  have h₃ := (((h.twist hd hi hm).sub (hm.diff.mono (hi.linear k))).sub
    (hw.prod hi hm)).add (hy.prod hi hn)
  have h₄ := ((h.twist hd hi hn).add (hw.prod hi hn)).sub (hy.prod hi hm)
  fin_cases i
  · apply (hz.mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack]
  · apply ((hz.sub he).mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack,W,Y,M,N]; ring
  · apply ((h₁.add h₂).mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack,W,Y,M,N]; ring
  · apply ((h₁.sub h₂).mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack,W,Y,M,N]; ring
  · apply ((h₃.add h₄).mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack,W,Y,M,N]; ring
  · apply ((h₃.sub h₄).mono (by linarith only [hi.nonneg k])).cong
    filter_upwards with y; simp [src,force,pack,W,Y,M,N]; ring

end
end Tidal.Amplify
