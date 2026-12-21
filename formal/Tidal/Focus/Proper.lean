import Tidal.Focus.Shear

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

/-- No geodesic hypothesis. The two orbit components may be arbitrary;
only the projected position and the clock enter the length comparison. -/
structure Clock (s : Model) (A d : ℝ) (x r w : V) (v : I → Frame.Vector) : Prop where
  projected : Rate x r
  time : ∀ i, (v i).o = d
  space : ∀ i, (v i).b = r i
  speed : ∀ i, w i^2 ≤ -s.metric (point A d (i,x i)) (v i) (v i)

variable {r w x : V} {v : I → Frame.Vector}

theorem Clock.disk (h : Clock s A d x r w v) (hd : 0 < d) (i : I) :
    (r i / (base s A hd).C (i,x i))^2 + (w i / (base s A hd).N (i,x i))^2 ≤ 1 := by
  let p := point A d (i,x i)
  have hh : (s.Bx p*r i)^2+(w i)^2 ≤ (d*s.N p)^2 := by
    have he : w i^2 ≤ -s.metric p (v i) (v i) := h.speed i
    unfold Model.metric Frame.inner at he
    rw [show s.eval p (v i) Axis.O = s.N p*d from congrArg (s.N p*·) (h.time i),
      show s.eval p (v i) Axis.B = s.Bx p*r i from congrArg (s.Bx p*·) (h.space i)] at he
    nlinarith only [he,sq_nonneg (s.eval p (v i) Axis.X),sq_nonneg (s.eval p (v i) Axis.Y)]
  have hb := s.Bpos p
  have hn := s.Npos p
  change (r i/(d*a s.g.v p))^2+(w i/(d*s.N p))^2 ≤ 1
  rw [← s.light,mul_div_assoc',div_div_eq_mul_div,div_pow,div_pow,← add_div]
  exact (div_le_one (by positivity)).mpr (by rw [mul_comm (r i)]; exact hh)

theorem Clock.trip (h : Clock s A d x r w v) (hd : 0 < d) :
    ∃ u v : V, (base s A hd).Trip x u v ∧ (base s A hd).length x v = total w := by
  let S := base s A hd
  have hc (i : I) : 0 < S.C.onPath x i := mul_pos hd (a_pos ..)
  have hn (i : I) : 0 < S.N.onPath x i := S.pos _
  refine ⟨ratio r _ hc,ratio w _ hn,⟨h.disk hd,h.projected.eq fun i => ?_⟩,?_⟩
  · exact ((mul_comm ..).trans (ratio_mul r _ hc i)).symm
  exact congrArg total (ContinuousMap.ext fun i => (mul_comm ..).trans (ratio_mul w _ hn i))

theorem finite (h : Clock s A d x r w v) (hd : 0 < d)
    (hk : 0 < k) (h₀ : ∀ y, k ≤ s.theta (A,y)) : total w < 3/k := by
  obtain ⟨_,_,ht,he⟩ := h.trip hd
  rw [← he]
  exact Strip.time_limit (periodic s hd A) (lapse_rate s hd A)
    (strict s hd A) hk (fun y => (h₀ y).trans_eq (initial s hd A y).symm) ht

end
end Tidal.Focus
