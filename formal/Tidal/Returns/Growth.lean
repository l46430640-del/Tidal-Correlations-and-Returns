import Tidal.Flux.Tail

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

/-! Continuation towards arbitrarily large area. All estimates refer to
forward segments. Their initial points need not be nontrivial. -/

def energy (y : State) := (y 2)^2+j y^2
def weighted (y : State) := exp (2*y 0)*h y

theorem derivative (hd : HasDerivAt f (field (f t)) t) :
    HasDerivAt (weighted ∘ f) (exp (2*f t 0)*
      (4*n (f t)^2+(f t 2)^2+φ (f t))/2) t := by
  have hl : HasDerivAt (fun u => f u 0) (n (f t)) t := hasDerivAt_pi.mp hd 0
  have hh : HasDerivAt (h ∘ f) (-j (f t)^2/2) t := (radial hd).dH
  apply ((hl.const_mul 2).exp.mul hh).congr_deriv
  simp only [Function.comp_apply]
  linear_combination exp (2*f t 0)/2 * constraint (f t)

theorem denergy (hd : HasDerivAt f (field (f t)) t) :
    HasDerivAt (energy ∘ f) (-2*n (f t)*j (f t)^2) t := by
  have q := radial hd
  apply ((q.hp.pow 2).add ((q.hR.mul q.hs.sinh).pow 2)).congr_deriv
  simp only [Function.comp_apply,Pi.mul_apply,j]
  ring

theorem segment (hf : ODE.Arc field y t f) (ht : 0 ≤ t) :
    energy (f t) ≤ energy y ∧ n (f t) ≤ n y ∧ weighted y ≤ weighted (f t) ∧
      (f t) 0 ≥ y 0 + n (f t)*t := by
  rw [← hf.init]
  have hn {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ t) (hrs : r ≤ s) :
      n (f s) ≤ n (f r) := by
    apply decreases (f := n ∘ f) hrs
    intro u hu
    have q := radial (hf.trace _ ⟨hr.trans hu.1,hu.2.trans hs⟩)
    exact ⟨_,q.hn,by linarith only [q.twist]⟩
  refine ⟨decreases (f := energy ∘ f) ht ?_,hn le_rfl le_rfl ht,?_,?_⟩
  · intro u hu
    exact ⟨_,denergy (hf.trace _ hu),by have : 0 < n (f u) := exp_pos _; nlinarith [mul_nonneg this.le (sq_nonneg (j (f u)))]⟩
  · apply increasing (f := weighted ∘ f) (a := 0) (b := t) _ (left_mem_Icc.mpr ht)
      (right_mem_Icc.mpr ht) ht
    intro u hu
    exact ⟨_,derivative (hf.trace _ hu),by have : 0 < φ (f u) := exp_pos _; positivity⟩
  have hh := deriv_compare (f := fun u => n (f t)*u) (g := fun u => f u 0) ht fun u hu =>
    ⟨_,n (f u),(hasDerivAt_id' u).const_mul _,hasDerivAt_pi.mp (hf.trace u hu) 0,by
      rw [mul_one]; exact hn hu.1 le_rfl hu.2⟩
  linarith

end
end Tidal.Returns
