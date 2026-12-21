import Tidal.Smooth.Level

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Disk Jets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {a : ℝ} {n : ℕ}
  {U : Set X} {f g : ℝ → X → ℂ}

namespace Slice

theorem add (h : Slice a U f) (k : Slice a U g) :
    Slice a U (fun t x => f t x + g t x) :=
  ⟨h.cont.add k.cont, fun _ ht _ hx => (h.diff _ ht _ hx).add (k.diff _ ht _ hx)⟩

theorem mul (h : Slice a U f) (k : Slice a U g) :
    Slice a U (fun t x => f t x * g t x) :=
  ⟨h.cont.mul k.cont, fun _ ht _ hx => (h.diff _ ht _ hx).mul (k.diff _ ht _ hx)⟩

theorem exp (h : Slice a U f) : Slice a U (fun t x => Complex.exp (f t x)) :=
  ⟨h.cont.cexp,fun _ ht _ hx => (h.diff _ ht _ hx).cexp⟩

end Slice

namespace Level

theorem const (c : ℂ) : Level a U n (fun _ _ => c) := by
  have h (c : ℂ) : Slice a U (fun _ _ => c) :=
    ⟨continuousOn_const,fun _ _ _ _ => differentiableAt_const _⟩
  induction n generalizing c with
  | zero => rw [Level]; exact h c
  | succ n ih =>
    exact create (h c) (fun t _ _ _ => (hasDerivAt_const t c).hasDerivWithinAt) (ih 0)

theorem time : Level a U n (fun t _ => (t:ℂ)) := by
  have h : Slice a U (fun t _ => (t:ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp continuous_fst).continuousOn,
      fun _ _ _ _ => differentiableAt_const _⟩
  cases n with
  | zero => rw [Level]; exact h
  | succ n =>
    refine create h ?_ (const 1)
    intro t _ _ _
    simpa using (hasDerivAt_id' t).ofReal_comp.hasDerivWithinAt (s := Ici a)

theorem add (h : Level a U n f) (k : Level a U n g) :
    Level a U n (fun t x => f t x + g t x) := by
  induction n generalizing f g with
  | zero => rw [Level]; exact h.base.add k.base
  | succ n ih =>
    obtain ⟨u,ht,hu⟩ := h.step
    obtain ⟨v,ks,hv⟩ := k.step
    exact create (h.base.add k.base) (fun t ht' x hx =>
      (ht t ht' x hx).add (ks t ht' x hx)) (ih hu hv)

theorem mul (h : Level a U n f) (k : Level a U n g) :
    Level a U n (fun t x => f t x * g t x) := by
  induction n generalizing f g with
  | zero => rw [Level]; exact h.base.mul k.base
  | succ n ih =>
    obtain ⟨u,ht,hu⟩ := h.step
    obtain ⟨v,ks,hv⟩ := k.step
    exact create (h.base.mul k.base) (fun t ht' x hx =>
      (ht t ht' x hx).mul (ks t ht' x hx)) ((ih hu k.lower).add (ih h.lower hv))

theorem exp (h : Level a U n f) : Level a U n (fun t x => Complex.exp (f t x)) := by
  induction n generalizing f with
  | zero => rw [Level]; exact h.base.exp
  | succ n ih =>
    obtain ⟨u,ht,hu⟩ := h.step
    exact create h.base.exp (fun t ht' x hx => (ht t ht' x hx).cexp) ((ih h.lower).mul hu)

theorem neg (h : Level a U n f) : Level a U n (fun t x => -f t x) := by
  simpa only [neg_one_mul] using (const (-1)).mul h

theorem sub (h : Level a U n f) (k : Level a U n g) :
    Level a U n (fun t x => f t x - g t x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem div (h : Level a U n f) (c : ℂ) : Level a U n (fun t x => f t x / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const c⁻¹)

theorem sq (h : Level a U n f) : Level a U n (fun t x => f t x ^ 2) := by
  simpa only [pow_two] using h.mul h

end Level

end
end Tidal.Smooth
