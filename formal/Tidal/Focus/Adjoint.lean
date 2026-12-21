import Tidal.Focus.Maximum
import Tidal.Focus.Factor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}

theorem Field.bounded (F : Field) (b : ℝ) :
    ∃ k ≥ (0:ℝ), ∀ x : V, Bound x b → Bound (F.onPath x) k := by
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := 0) (b := 1) |>.prod
    (isCompact_Icc (a := -b) (b := b))).exists_bound_of_continuousOn F.smooth.continuous.continuousOn
  exact ⟨max 0 c,le_max_left ..,fun x hx i =>
    (hc (i,x i) ⟨i.2,abs_le.mp (hx i)⟩).trans (le_max_right ..)⟩

namespace Strip

def tilt (s : Strip) (x u : V) := s.h.onPath x + s.a.onPath x*u
def force (s : Strip) (x u v p : V) := -(s.tilt x u)*p + -(s.a.onPath x*v)

structure Adjoint (s : Strip) (x u v p : V) : Prop where
  finish : p 1 = 0
  rate : Rate p (s.force x u v p)

theorem Period.limits (hp : s.Period P) :
    ∃ k ≥ (0:ℝ), ∀ x u v : V, s.Trip x u v → x 0 ∈ Icc 0 P →
      Bound (s.tilt x u) k ∧ Bound (s.a.onPath x*v) k := by
  obtain ⟨c,hc,hb⟩ := hp.bound
  obtain ⟨A,hA,ha⟩ := s.a.bounded (P+c)
  obtain ⟨B,hB,hh⟩ := s.h.bounded (P+c)
  refine ⟨B+A,by positivity,fun x u v h h₀ => ?_⟩
  have ht : Slope x c := h.travel.slope fun i =>
    (hb x |>.prod h.first i).trans_eq (mul_one _)
  have hx := ht.bound hc (show |x 0| ≤ P by rw [abs_of_nonneg h₀.1]; exact h₀.2)
  have hu := (ha x hx).prod h.first
  have hv := (ha x hx).prod h.second
  rw [mul_one] at hu hv
  exact ⟨(hh x hx).sum hu,fun i => (hv i).trans (le_add_of_nonneg_left hB)⟩

theorem Period.adjoint (hp : s.Period P) :
    ∃ k ≥ (0:ℝ), ∀ x u v : V, s.Trip x u v → x 0 ∈ Icc 0 P →
      ∃ p, s.Adjoint x u v p ∧ Bound (s.force x u v p) k := by
  obtain ⟨b,hb,h⟩ := hp.limits
  refine ⟨b*(exp b*(exp b*b+exp b*b))+b,by positivity,fun x u v ht hi => ?_⟩
  obtain ⟨hx,hy⟩ := h x u v ht hi
  obtain ⟨p,he,hr,hp⟩ := linear hb hx.neg hy.neg
  exact ⟨p,⟨he,hr⟩,(hx.neg.prod hp).sum hy.neg⟩

end Strip

end
end Tidal.Focus
