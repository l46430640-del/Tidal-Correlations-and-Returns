import Tidal.Matrix.Invariant
import Tidal.Particle.Shell

open Set Filter Topology Real
namespace Tidal.Boost
noncomputable section
open Turn Tidal.Frame Frame.Axis Particle Tides
open scoped Classical Matrix

/-! The curvature in the wedge basis (i,0),(j,k), using
the reverse order in the second slot. This convention gives
the electric block the sign in the Letter. -/

variable {d : Jet} (h : Equations d)
include h

theorem mixed (i j : Fin 3) :
    curvature d (space i) O (minus j) (plus j) = -(M d.u d.b).entry i j := by
  fin_cases i <;> fin_cases j <;>
    simp [space,plus,minus,M,Sym.entry,curvature,derivative,contract,gamma,bracket,
      h.g,h.z,h.twist,tr] <;> linarith only [h.momentum]

theorem spatial (i j : Fin 3) :
    curvature d (plus i) (minus i) (minus j) (plus j) = -(E d.u d.b).entry i j := by
  fin_cases i <;> fin_cases j <;>
    simp [plus,minus,E,Sym.entry,curvature,derivative,contract,gamma,bracket,
      tr] <;> linarith only [h.momentum,h.energy]

omit h in
theorem parts (i j : Fin 3) :
    (W d.u d.b).entry i j = ⟨(E d.u d.b).entry i j,(M d.u d.b).entry i j⟩ := by
  fin_cases i <;> fin_cases j <;> rfl

abbrev Four := Axis → ℝ
abbrev Three := Fin 3 → ℂ

def wedge (p q : Four) : Three := fun i =>
  ⟨p (space i)*q O-p O*q (space i),p (plus i)*q (minus i)-p (minus i)*q (plus i)⟩

def block (d : Jet) (i j : Fin 3) (x y : ℂ) :=
    x.re*y.re*curvature d (space i) O O (space j)
  + x.im*y.re*curvature d (plus i) (minus i) O (space j)
  + x.re*y.im*curvature d (space i) O (minus j) (plus j)
  + x.im*y.im*curvature d (plus i) (minus i) (minus j) (plus j)

def tidal (d : Jet) (p q r s : Four) :=
  ∑ i, ∑ j, block d i j (wedge p q i) (wedge s r j)

def dual (m : Mat) (x y : Three) := ∑ i, ∑ j, x i * m i j * y j

theorem action (p q r s : Four) :
    tidal d p q r s = (dual (Matrix.of (W d.u d.b).entry) (wedge p q) (wedge s r)).re := by
  simp only [tidal,dual,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hm : curvature d (plus i) (minus i) O (space j) = -(M d.u d.b).entry i j :=
    neg_eq_iff_eq_neg.mp (h.magnetic i j)
  have he : curvature d (space i) O O (space j) = _ := h.electric i j
  rw [block,he,hm,mixed h,spatial h,Matrix.of_apply,parts]
  simp only [Complex.mul_re,Complex.mul_im]
  ring

def observed (d : Jet) (e : Axis → Four) : Mat :=
  Matrix.of fun i j => ⟨tidal d (e (space i)) (e O) (e O) (e (space j)),
    -tidal d (e (plus i)) (e (minus i)) (e O) (e (space j))⟩

omit h in
theorem pairwise (m o : Mat) (i j : Fin 3) :
    dual m (o i) (o j) = (o*m*oᵀ) i j := by
  simp only [dual,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem action_matrix {e : Axis → Four} {o : Mat}
    (ht : ∀ i, wedge (e (space i)) (e O) = o i)
    (hs : ∀ i j, wedge (e (plus i)) (e (minus i)) j = Complex.I * o i j) :
    observed d e = o*Matrix.of (W d.u d.b).entry*oᵀ := by
  ext i j : 1
  have hd (m : Mat) :
      dual m (wedge (e (plus i)) (e (minus i))) (o j) = Complex.I*dual m (o i) (o j) := by
    simp only [dual,hs,mul_assoc,Finset.mul_sum]
  simp only [observed,Matrix.of_apply,action h,ht,hd,pairwise,Complex.I_mul_re,neg_neg]

end
end Tidal.Boost
