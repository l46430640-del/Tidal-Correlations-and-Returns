import Tidal.Jets.Local

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}

/-- Equality of spatial derivatives of orders strictly below `n` at `a`. -/
def Same (e a : X) (n : ℕ) (f g : X → ℂ) :=
  ∀ i < n, (D e)^[i] f a = (D e)^[i] g a

namespace Same

theorem refl (e a : X) (n : ℕ) (f : X → ℂ) : Same e a n f f := fun _ _ => rfl

theorem symm (h : Same e a n f g) : Same e a n g f := fun i hi => (h i hi).symm

theorem trans (p : Same e a n f g) (q : Same e a n g h) : Same e a n f h :=
  fun i hi => (p i hi).trans (q i hi)

theorem mono (p : Same e a n f g) (hm : m ≤ n) : Same e a m f g :=
  fun i hi => p i (hi.trans_le hm)

theorem empty (e a : X) (f g : X → ℂ) : Same e a 0 f g := fun _ hi => by omega

theorem value (p : Same e a n f g) (hn : 0 < n) : f a = g a := p 0 hn

theorem lower (p : Same e a (n+1) f g) : Same e a n (D e f) (D e g) := by
  intro i hi
  simpa only [Function.iterate_succ_apply] using p (i+1) (Nat.succ_lt_succ hi)

theorem lift (h : f a = g a) (p : Same e a n (D e f) (D e g)) : Same e a (n+1) f g := by
  rintro (_|i) hi
  · exact h
  · simpa only [Function.iterate_succ_apply] using p i (Nat.lt_of_succ_lt_succ hi)

theorem germ (p : f =ᶠ[𝓝 a] g) : Same e a n f g := by
  induction n generalizing f g with
  | zero => exact empty _ _ _ _
  | succ n ih => exact lift p.self_of_nhds (ih (D_congr _ p))

theorem congr (p : Same e a n f g) (hf : h =ᶠ[𝓝 a] f) (hg : k =ᶠ[𝓝 a] g) :
    Same e a n h k := ((germ hf).trans p).trans (germ hg.symm)

variable [FiniteDimensional ℂ X]

theorem add (p : Same e a n f g) (q : Same e a n h k) (hf : Local a f) (hg : Local a g)
    (hh : Local a h) (hk : Local a k) : Same e a n (f+h) (g+k) := by
  induction n generalizing f g h k with
  | zero => exact empty _ _ _ _
  | succ n ih =>
    refine lift (congrArg₂ (·+·) (p.value (by omega)) (q.value (by omega))) ?_
    exact (ih p.lower q.lower (hf.derivative _) (hg.derivative _) (hh.derivative _)
      (hk.derivative _)).congr (D_add _ hf hh) (D_add _ hg hk)

theorem sub (p : Same e a n f g) (q : Same e a n h k) (hf : Local a f) (hg : Local a g)
    (hh : Local a h) (hk : Local a k) : Same e a n (f-h) (g-k) := by
  induction n generalizing f g h k with
  | zero => exact empty _ _ _ _
  | succ n ih =>
    refine lift (congrArg₂ (·-·) (p.value (by omega)) (q.value (by omega))) ?_
    exact (ih p.lower q.lower (hf.derivative _) (hg.derivative _) (hh.derivative _)
      (hk.derivative _)).congr (D_sub _ hf hh) (D_sub _ hg hk)

theorem mul (p : Same e a n f g) (q : Same e a n h k) (hf : Local a f) (hg : Local a g)
    (hh : Local a h) (hk : Local a k) : Same e a n (f*h) (g*k) := by
  induction n generalizing f g h k with
  | zero => exact empty _ _ _ _
  | succ n ih =>
    refine lift (congrArg₂ (·*·) (p.value (by omega)) (q.value (by omega))) ?_
    have h₁ := ih (p.mono n.le_succ) q.lower hf hg (hh.derivative _) (hk.derivative _)
    have h₂ := ih (q.mono n.le_succ) p.lower hh hk (hf.derivative _) (hg.derivative _)
    exact (h₁.add h₂ (hf.mul (hh.derivative _)) (hg.mul (hk.derivative _))
      (hh.mul (hf.derivative _)) (hk.mul (hg.derivative _))).congr
      (D_mul _ hf hh) (D_mul _ hg hk)

theorem inv (p : Same e a n f g) (hf : UnitAt a f) (hg : UnitAt a g) :
    Same e a n f⁻¹ g⁻¹ := by
  have hv := p.symm.mul (refl _ _ _ (f⁻¹*g⁻¹)) hg.1 hf.1 (hf.inv.mul hg.inv) (hf.inv.mul hg.inv)
  apply hv.congr
  · filter_upwards [hg.near] with y hy
    simp only [Pi.mul_apply,Pi.inv_apply]
    field_simp
  · filter_upwards [hf.near] with y hy
    simp only [Pi.mul_apply,Pi.inv_apply]
    field_simp

theorem div (p : Same e a n f g) (q : Same e a n h k) (hf : Local a f) (hg : Local a g)
    (hh : UnitAt a h) (hk : UnitAt a k) : Same e a n (f/h) (g/k) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact p.mul (q.inv hh hk) hf hg hh.inv hk.inv

theorem ratio (p : Same e a n f g) (hh : Local a h) (hf : UnitAt a f) (hg : UnitAt a g) :
    Same e a n (h/f) (h/g) :=
  (refl _ _ _ _).div p hh hh hf hg

end Same

end
end Tidal.Jets
