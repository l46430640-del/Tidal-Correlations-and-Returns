import Tidal.Collar.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Realize Takeoff Weighted
open scoped ContDiff ENat
variable {a r p d : Piece} {x y z A B w δ P : ℝ} {k : ℕ}

namespace Piece

def move (a : Piece) (z : ℝ) : Piece :=
  ⟨fun j x => a.p j (x+z),fun x => a.d (x+z),fun x => a.q (x+z)⟩

@[simp] theorem move_zero (a : Piece) : a.move 0 = a := by simp [move]

theorem move_add (a : Piece) (x y : ℝ) : (a.move x).move y = a.move (y+x) := by
  simp [move,add_assoc]

theorem Same.symm (h : a.Same p x) : p.Same a x :=
  ⟨fun _ => (h.1 _).symm,h.2.1.symm,h.2.2.symm⟩

theorem Same.trans (h : a.Same p x) (e : p.Same d x) : a.Same d x :=
  ⟨fun _ => (h.1 _).trans (e.1 _),h.2.1.trans e.2.1,h.2.2.trans e.2.2⟩

theorem same (a : Piece) (x : ℝ) : a.Same a x := ⟨fun _ => rfl,rfl,rfl⟩

def Germ (a p : Piece) (x : ℝ) := ∀ᶠ y in 𝓝 x, a.Same p y

theorem Germ.symm (h : a.Germ p x) : p.Germ a x := h.mono fun _ hi => hi.symm

theorem Germ.trans (h : a.Germ p x) (e : p.Germ d x) : a.Germ d x :=
  (h.and e).mono fun _ hi => hi.1.trans hi.2

theorem germ (a : Piece) (x : ℝ) : a.Germ a x := .of_forall (same a)

theorem Germ.field (h : a.Germ p x) (j : Field) : a.p j =ᶠ[𝓝 x] p.p j :=
  h.mono fun _ hi => hi.1 j

theorem Germ.twist (h : a.Germ p x) : a.d =ᶠ[𝓝 x] p.d := h.mono fun _ hi => hi.2.1

theorem Germ.q (h : a.Germ p x) : a.q =ᶠ[𝓝 x] p.q := h.mono fun _ hi => hi.2.2

theorem Germ.valid (h : a.Germ p x) (hp : p.Valid x) : a.Valid x := by
  refine ⟨fun j => (hp.smooth j).congr_of_eventuallyEq (h.field j),
    hp.twist.congr_of_eventuallyEq h.twist,hp.potential.congr_of_eventuallyEq h.q,
    by rw [(h.field .n).self_of_nhds]; exact hp.positive,
    by rw [h.q.deriv_eq,(h.field .F).self_of_nhds,hp.exact],?_⟩
  unfold constraint
  simp only [(h.field _).self_of_nhds,(h.field _).deriv_eq,h.twist.deriv_eq]
  exact hp.zero

theorem Germ.signals (h : a.Germ p x) (A : ℝ) (j : Signal) :
    signal a A j =ᶠ[𝓝 x] signal p A j := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have hf := Germ.field hy
  rcases j with j|(_|j)
  · cases j <;> simp only [signal,values,(hf _).self_of_nhds,(hf _).deriv_eq,
      (Germ.twist hy).self_of_nhds]
  · exact (Germ.q hy).self_of_nhds
  · fin_cases j <;> simp [signal,U,(hf _).self_of_nhds,(hf _).deriv_eq]

theorem Valid.move (h : a.Valid (x+z)) : (a.move z).Valid x := by
  have hc : ContDiffAt ℝ ∞ (fun t => t+z) x := by fun_prop
  have ht {f : ℝ → ℝ} (he : ContDiffAt ℝ ∞ f (x+z)) : ContDiffAt ℝ ∞ (fun t => f (t+z)) x :=
    he.comp x hc
  refine ⟨fun j => ht (h.smooth j),ht h.twist,ht h.potential,h.positive,?_,?_⟩
  · rw [Piece.move,deriv_comp_add_const]; exact h.exact
  · simp only [constraint,Piece.move,deriv_comp_add_const]; exact h.zero

theorem move_signal (a : Piece) (z A : ℝ) (j : Signal) :
    signal (a.move z) A j = fun x => signal a A j (x+z) := by
  funext x
  rcases j with j|(_|j)
  · cases j <;> simp [signal,values,move,deriv_comp_add_const]
  · rfl
  · fin_cases j <;> simp [signal,U,move,deriv_comp_add_const]

end Piece

theorem Cost.cong (h : Cost A w B k p r x) (hp : a.Germ p x) (hr : d.Germ r x) :
    Cost A w B k a d x := fun j =>
  (h j).cong ((hp.signals A j).sub (hr.signals A j))

theorem Cost.move (h : Cost A w B k a r (x+z)) :
    Cost A w B k (a.move z) (r.move z) x := by
  intro j
  have he : signal (a.move z) A j - signal (r.move z) A j =
      fun t => (signal a A j - signal r A j) (t+z) := by rw [Piece.move_signal,Piece.move_signal]; rfl
  rw [he]
  refine ⟨(h j).smooth.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun t => t+z) x),fun i hi => ?_⟩
  simp only [jet,iteratedDeriv_comp_add_const]; exact (h j).bounds i hi

theorem Cost.self (hB : 0 ≤ B) (hw : 0 ≤ w) (k : ℕ) (x A : ℝ) (a : Piece) :
    Cost A w B k a a x := by
  intro j
  rw [sub_self]
  exact (Control.const (0:ℝ)).mono (by rw [abs_zero]; positivity)

end
end Tidal.Collar
