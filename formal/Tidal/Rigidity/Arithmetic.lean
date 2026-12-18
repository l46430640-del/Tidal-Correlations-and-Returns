import Tidal.Rigidity.Rank

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical

/-! Product and chain rules for the generators of the radial
algebra. We work in lambda time, so the force law is polynomial. -/

variable {U : Set Base} {A : Collection} {f g : FieldOn} {x y : Base}

theorem mem_add (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x+g x) ∈ A := A.add_mem hf hg
theorem mem_sub (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x-g x) ∈ A := A.sub_mem hf hg
theorem mem_neg (hf : f ∈ A) : (fun x => -f x) ∈ A := A.neg_mem hf
theorem mem_mul (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x*g x) ∈ A := A.mul_mem hf hg
theorem mem_pow {n : ℕ} (hf : f ∈ A) : (fun x => f x^n) ∈ A := A.pow_mem hf _
theorem mem_div {c : ℝ} (hf : f ∈ A) : (fun x => f x/c) ∈ A := by
  simp only [div_eq_mul_inv]
  exact mem_mul hf (const_mem _ _)

theorem temporal {f g : ℝ → ℝ}
    (h : ∀ x ∈ U, HasDerivAt f (g x.1) x.1) (hg : (fun x => g x.1) ∈ A) :
    Closed U A (fun x => f x.1) := by
  intro w
  exact ⟨_,mem_mul hg (const_mem A w.1),fun x hx =>
    ⟨_,(h x hx).comp_hasFDerivAt x hasFDerivAt_fst,rfl⟩⟩

theorem spatial {f g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : (fun x => g x.2) ∈ A) :
    Closed U A (fun x => f x.2) := by
  intro w
  exact ⟨_,mem_mul hg (const_mem A w.2),fun x _ =>
    ⟨_,(h _).comp_hasFDerivAt x hasFDerivAt_snd,rfl⟩⟩

end
end Tidal.Rigidity
