import Tidal.Semicircle.Sector
import Tidal.Prism.Twin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

def density (c s a b : ℝ) := a*c^2+b*s^2
def twist (c s a b : ℝ) := 2*(a-b)*c*s

structure Principal (o : Orbit) (t c s : ℝ) : Prop where
  unit : c^2+s^2 = 1
  first : density c s (upper o t) (lower o t) = o.n t
  second : twist c s (upper o t) (lower o t) = √(o.φ t)

theorem principal (ht : o.a ≤ t) : ∃ c s, Principal o t c s := by
  have hh := o.hpos ht
  obtain ⟨b,c,s,hb,hu,hn,hd,hm⟩ := Zoom.diagonal (x := o.n t/o.h t)
    (div_pos (sqrt_pos.mpr (o.φpos ht)) hh)
  have hf : 4*(b*o.h t)*(o.h t-b*o.h t) = o.e t := by
    field_simp at hm
    rw [sq_sqrt (o.φpos ht).le] at hm
    linarith only [hm,o.constraint ht]
  have he : 2*(b*o.h t)-o.h t = gap o t := by
    apply (sq_eq_sq₀ (by linarith only [mul_lt_mul_of_pos_right hb hh]) (positive ht).le).mp
    rw [gap_sq ht]
    linarith only [hf]
  have ha : upper o t = b*o.h t := by unfold upper; linarith only [he]
  have hl : lower o t = o.h t-b*o.h t := by unfold lower; linarith only [he]
  rw [eq_div_iff hh.ne'] at hn hd
  refine ⟨c,s,hu,?_,?_⟩
  · rw [ha,hl,density,← hn]
    ring
  rw [ha,hl,twist,← hd]
  ring

theorem change (hp : Principal o t c s) (ht : o.a ≤ t) (hu : o.a ≤ u) :
    |o.n t-density c s (upper o u) (lower o u)| ≤ |o.h t-o.h u| ∧
    |√(o.φ t)-twist c s (upper o u) (lower o u)| ≤ |o.h t-o.h u| := by
  have hc : c^2 ≤ 1 := by linarith only [hp.unit,sq_nonneg s]
  have hs : s^2 ≤ 1 := by linarith only [hp.unit,sq_nonneg c]
  have hx : |2*c*s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hp.unit,sq_nonneg (c-s),sq_nonneg (c+s)]
  rw [← hp.first,← hp.second,← variation ht hu]
  generalize upper o t = A, upper o u = A', lower o t = B, lower o u = B'
  constructor
  · rw [show density c s A B-density c s A' B' = (A-A')*c^2+(B-B')*s^2 by unfold density; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg c),abs_of_nonneg (sq_nonneg s)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
      (mul_le_of_le_one_right (abs_nonneg _) hs)
  rw [show twist c s A B-twist c s A' B' = ((A-A')-(B-B'))*(2*c*s) by unfold twist; ring,
    abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_sub ..)

theorem measured (w : Train) (i : ℕ) :
    upper w.o (w.z i)/w.H i = Panorama.major (Passage.ratio w i) ∧
    lower w.o (w.z i)/w.H i = 1-Panorama.major (Passage.ratio w i) := by
  have hv := w.vpos i
  have hh := hv.trans (w.vlt i)
  have he := at_zero w i
  rw [shape,Surge.height,sqrt_sq hv.le] at he
  have hp : upper w.o (w.z i)/w.H i = Panorama.major (Passage.ratio w i) := by
    rw [Panorama.major,Panorama.parameter_eq,← he,Passage.ratio]
    field_simp
  have hu : upper w.o (w.z i)+lower w.o (w.z i) = w.H i := (roots (w.starts i)).2.2.2.1
  refine ⟨hp,?_⟩
  rw [← hp,eq_sub_iff_add_eq,← add_div,add_comm,hu,div_self hh.ne']

end
end Tidal.Semicircle
