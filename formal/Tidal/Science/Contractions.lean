import Tidal.Science.Geometry

namespace Tidal.Contractions
noncomputable section
open Tidal.Frame Axis Symmetry Boost
open scoped Classical Matrix

/-! The convention is C_abcd = g(e_a, R(e_c,e_d)e_b), with volume
form 0123 = 1 in the observer's tetrad. -/

def C (g : Weaver.Metric) (K : ℝ) (p : Weaver.Point) (e : Axis → Four)
    (a b c d : Axis) :=
  applyFour (fun i j k l => Frame.sign l * tensor g K p i j k l)
    (e c) (e d) (e b) (e a)

-- Spatial volume form. In the first pair i0 of the left dual both
-- contracted indices are spatial and the volume form has the minus sign.
def ε (i j k : Fin 3) : ℝ :=
  (Matrix.of (fun a b : Fin 3 => if ![i,j,k] a = b then (1:ℝ) else 0)).det

def magnetic (R : Axis → Axis → Axis → Axis → ℝ) (i j : Fin 3) : ℝ :=
  - (∑ a : Fin 3, ∑ b : Fin 3, ε i a b * R (space a) (space b) (space j) O) / 2

private theorem swap (d : Jet) (h : Equations d) (x y z w : Four) :
    tidal d x y z w = tidal d w z y x := by
  rw [action h,action h]
  apply congrArg Complex.re
  unfold Boost.dual
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (W d.u d.b).entry j i = (W d.u d.b).entry i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.of_apply,Matrix.of_apply,he]
  ring

private theorem reverse (d : Jet) (x y z w : Four) :
    tidal d x y z w = -tidal d y x z w := by
  simp only [tidal,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Boost.block,wedge]
  ring

private theorem leftDual (R : Axis → Axis → Axis → Axis → ℝ)
    (h : ∀ a b c d, R b a c d = -R a b c d) (i j : Fin 3) :
    magnetic R i j = -R (plus i) (minus i) (space j) O := by
  fin_cases i <;>
    simp [magnetic,Fin.sum_univ_three,ε,Matrix.det_fin_three,space,plus,minus]
  · rw [h Y B]
    ring
  · rw [h B X]
    ring
  · rw [h X Y]
    ring

/-- Full contraction in vacuum, including the powers of the lapse and
the twist, before passing to the scalar speciality index. -/
theorem components {g : Weaver.Metric} {p : Weaver.Point} {K : ℝ}
    (s : Weaver.Cylinder g) (hp : 0 < p.1) (hk : 0 < K) (e : Axis → Four)
    (i j : Fin 3) :
    let g' := withTwist g K
    let W := Symmetry.matrix g' K p e
    (W i j).re = C g' K p e (space i) O (space j) O ∧
      (W i j).im = magnetic (C g' K p e) i j := by
  intro g' W
  have ht (a b c d) : C g' K p e a b c d = C g' K p e c d a b := by
    simp only [g',C,component s hk hp]
    rw [swap (Vacuum.jet g p) (Vacuum.equations ..)]
  have ha (a b c d) : C g' K p e b a c d = -C g' K p e a b c d := by
    rw [ht b,ht a]
    simp only [g',C,component s hk hp]
    rw [reverse _ (e b),mul_neg]
  rw [leftDual _ ha,ht (space i),ht (plus i)]
  exact ⟨rfl,rfl⟩

/-- Both contractions on the actual proper-time record. -/
theorem measured {g : Weaver.Metric} {A H x : ℝ} {b : Letter.Logbook A H x}
    (s : Weaver.Cylinder g) (f : Letter.Axes b) {r : ℝ} (hr : r ∈ b.life)
    (i j : Fin 3) :
    let e := f.e (b.parameter r)
    let R := C g 1 (b.site r) e
    Gauge.Ortho e ∧ (f.weyl g r i j).re = R (space i) O (space j) O ∧
      (f.weyl g r i j).im = magnetic R i j := by
  intro e R
  refine ⟨f.ortho _ (b.time hr).1,?_⟩
  have h := components s (p := b.site r) (Weaver.radius_pos _) one_pos e i j
  rw [Symmetry.unit] at h
  rw [← f.physical s]
  exact h

end
end Tidal.Contractions
