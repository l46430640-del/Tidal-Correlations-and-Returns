import Tidal.Disk.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {a e : X} {f g h k : X → ℂ} {m n : ℕ}

/-- Spatial differentiation. The other complex coordinates are free parameters. -/
def D (e : X) (f : X → ℂ) (x : X) := fderiv ℂ f x e

/-- Holomorphic on a neighborhood of the specified point. -/
def Local (a : X) (f : X → ℂ) := ∀ᶠ y in 𝓝 a, DifferentiableAt ℂ f y

/-- The germ is a unit in the ring of local holomorphic functions. -/
def UnitAt (a : X) (f : X → ℂ) := Local a f ∧ f a ≠ 0

theorem Local.atPoint (hf : Local a f) : DifferentiableAt ℂ f a :=
  Filter.Eventually.self_of_nhds hf

theorem Local.add (hf : Local a f) (hg : Local a g) : Local a (f+g) :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem Local.sub (hf : Local a f) (hg : Local a g) : Local a (f-g) :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem Local.mul (hf : Local a f) (hg : Local a g) : Local a (f*g) :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem Local.const (a : X) (c : ℂ) : Local a (fun _ => c) :=
  .of_forall fun _ => differentiableAt_const _

theorem UnitAt.near (hf : UnitAt a f) : ∀ᶠ y in 𝓝 a, f y ≠ 0 :=
  hf.1.atPoint.continuousAt.eventually_ne hf.2

theorem UnitAt.inv (hf : UnitAt a f) : Local a f⁻¹ :=
  (hf.1.and hf.near).mono fun _ h => h.1.inv h.2

theorem Local.div (hf : Local a f) (hg : UnitAt a g) : Local a (f/g) := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

theorem UnitAt.div (hf : UnitAt a f) (hg : UnitAt a g) : UnitAt a (f/g) :=
  ⟨hf.1.div hg,div_ne_zero hf.2 hg.2⟩

theorem D_congr (e : X) (hf : f =ᶠ[𝓝 a] g) : D e f =ᶠ[𝓝 a] D e g :=
  (hf.fderiv (𝕜 := ℂ)).mono fun _ h => congrArg (fun F : X →L[ℂ] ℂ => F e) h

theorem D_add (e : X) (hf : Local a f) (hg : Local a g) :
    D e (f+g) =ᶠ[𝓝 a] D e f + D e g := by
  filter_upwards [hf,hg] with y hy hy'
  simp [D,fderiv_add hy hy']

theorem D_sub (e : X) (hf : Local a f) (hg : Local a g) :
    D e (f-g) =ᶠ[𝓝 a] D e f - D e g := by
  filter_upwards [hf,hg] with y hy hy'
  simp [D,fderiv_sub hy hy']

theorem D_mul (e : X) (hf : Local a f) (hg : Local a g) :
    D e (f*g) =ᶠ[𝓝 a] f * D e g + g * D e f := by
  filter_upwards [hf,hg] with y hy hy'
  simp [D,fderiv_mul hy hy']

variable [FiniteDimensional ℂ X]

theorem Local.derivative (hf : Local a f) (e : X) : Local a (D e f) := by
  obtain ⟨U,hU,ho,ha⟩ := _root_.mem_nhds_iff.mp hf
  filter_upwards [ho.mem_nhds ha] with y hy
  exact Disk.variation e ho (fun _ hx => hU hx) hy

theorem Local.iterate (hf : Local a f) (e : X) (n : ℕ) : Local a ((D e)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.derivative _

end
end Tidal.Jets
