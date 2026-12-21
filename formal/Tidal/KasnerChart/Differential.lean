import Tidal.KasnerChart.Spatial
import Tidal.KasnerChart.Inverse

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

def chart (s : Model) (α β : ℝ) (p : Space) : Space :=
  (remain s p.1,straighten s α β p.2)
def direction (v : Frame.Vector) : Space := (v.o,![v.x,v.y,v.b])

theorem differential (h : Branch s.P s.g) (α β : ℝ) {f : ℝ → Space} {v : Frame.Vector}
    (hd : HasDerivAt f (direction v) t) :
    HasDerivAt (fun u => chart s α β (f u))
      (tangent s α β (f t).1 ((f t).2 2) v) t := by
  have hc := hasDerivAt_pi.mp hd.snd
  have hb : HasDerivAt (fun u => (f u).2 2) v.b t := hc 2
  have hm : HasDerivAt (fun u => (f u).2 1) v.y t := hc 1
  have ha : HasDerivAt (fun u => (f u).2 0) v.x t := hc 0
  have hi (i : Fin 2) := (Replica.antiderivative_diff (s.initial.smooth i) _).comp t hb
  have hw := hm.add (hi 1)
  have hf : HasDerivAt (fun u => straighten s α β (f u).2)
      ![X s ((f t).2 2) v,Y s β ((f t).2 2) v,Y s α ((f t).2 2) v] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (ha.add (hi 0)).add (hw.const_mul _)
    · exact hw.add ((hb.div_const s.K).const_mul _)
    exact hw.add ((hb.div_const s.K).const_mul _)
  exact ((derivative h (f t).1 ((f t).2 2)).comp t hd.fst).prodMk hf

/-- The normal clock is the Kasner time and the two positive powers
use the roots to label the fixed spatial one-forms. -/
theorem pullback (h : Branch s.P s.g) (r : Roots s.g α β) (p : Space) (v w : Frame.Vector) :
    s.metric (p.1,p.2 2) v w = kasner s α β (chart s α β p).1
      (fderiv ℝ (chart s α β) p (direction v)) (fderiv ℝ (chart s α β) p (direction w)) := by
  have hs : ContDiff ℝ ∞ (chart s α β) :=
    ((smooth_time h).comp contDiff_fst).prodMk ((smooth s α β).1.comp contDiff_snd)
  have he (v : Frame.Vector) : fderiv ℝ (chart s α β) p (direction v) =
      tangent s α β p.1 (p.2 2) v := by
    let f := fun u : ℝ => p + u • direction v
    have hd : HasDerivAt f (direction v) 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (direction v)).const_add p)
    have hh := ((hs.differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt 0 hd).unique
      (differential h α β hd)
    simpa [f] using hh
  rw [he,he,metric h r,clock h]
  rfl

end
end Tidal.KasnerChart
