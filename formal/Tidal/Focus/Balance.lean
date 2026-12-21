import Tidal.Focus.Square

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

def boundary (s : Strip) (d : ℝ) (x p : V) :=
  ratio (s.expansion x p d*(s.left x p*s.left x p)) (s.speed x p) (s.speed_pos x p)

theorem identity {l : Field} (s : Strip) (d : ℝ) {z : V}
    (hz : s.B.onPath x*z = vertical p*s.left x p) (i : I) :
    s.speed x p i*(s.index x p (s.angle x p) z i+3*s.speed x p i) -
      s.growth x p i*(s.left x p i)^2 +
        2*s.expansion x p d i*s.left x p i*s.speed x p i +
        s.expansion x p d i*(s.left x p i)^2*s.driftRate l x p i = s.extra l d x p i := by
  have he := s.index_eq x p z hz i
  let q := ((i:ℝ),x i)
  have hh := square (L := l q) (h := s.h q) (a := s.a q) (X := s.C q*s.a.dx q)
    (Y := s.C q*s.h.dx q) (H := s.h.dt q) (f := s.left x p i)
    (w := s.speed x p i) (r := s.index x p (s.angle x p) z i)
    (k := s.remainder l d i (x i) (lateral p i) (vertical p i)) (d := d) (unit p i) rfl
    (by unfold q; rw [he]; ring)
  simp only [growth,expansion,driftRate,drift,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,Field.apply,fixed_apply]
  dsimp only [q] at hh
  convert! hh using 1
  ring

theorem Longest.balance (h : s.Longest x p) {l : Field}
    (hl : ∀ q, s.N.dt q = l q*s.N q) {z : V} (hz : s.B.onPath x*z = vertical p*s.left x p)
    (d : ℝ) :
    Rate (s.boundary d x p)
      (s.index x p (s.angle x p) z+fixed 3*s.speed x p-s.saving l d x p) := by
  have hx := (h.growth_rate d).mul ((s.left_rate x p).mul (s.left_rate x p))
  apply (quotient hx (h.ratio hl) (s.speed_pos x p)).eq
  intro i
  apply mul_right_cancel₀ (s.speed_pos x p i).ne'
  rw [ratio_mul,ContinuousMap.sub_apply,ContinuousMap.sub_apply,sub_mul,saving,ratio_mul]
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,
    fixed_apply,ContinuousMap.neg_apply]
  linear_combination -(s.identity (l := l) d hz i)

end Strip

end
end Tidal.Focus
