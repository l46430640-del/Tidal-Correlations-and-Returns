import Tidal.Stability.Estimate

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! Time reversal and normalization to a compact slab. -/

variable {ι : Type} [Fintype ι] {A B P t : ℝ}
  {E : System ι} {f g : Point → Vec ι}

def reflect (E : System ι) : System ι where
  V w := -E.V (-w.1,w.2)
  F w := -E.F (-w.1,w.2)
  velocity := (E.velocity.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg
  force := (E.force.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg

def rev (f : Point → Vec ι) (p : Point) := f (-p.1,p.2)

theorem reverse (hf : Sol E P f) : Sol (reflect E) P (rev f) := by
  refine ⟨hf.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd),fun t => hf.period (-t),?_⟩
  rintro ⟨t,x⟩
  have h (i : ι) := (contDiff_pi.mp hf.smooth i).differentiable (by simp)
  have h' (i : ι) := (contDiff_pi.mp
    (show ContDiff ℝ ∞ (rev f) from hf.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd)) i).differentiable (by simp)
  have hx : X (rev f) (t,x) = X f (-t,x) := by
    funext i
    exact (Weaver.angular (h' i (t,x))).unique (Weaver.angular (h i (-t,x)))
  have ht : T (rev f) (t,x) = -(T f (-t,x)) := by
    funext i
    have hv := (Weaver.radial (h i (-t,x))).comp t (hasDerivAt_id' t).neg
    exact (Weaver.radial (h' i (t,x))).unique (hv.congr_deriv (by simp [T,D]))
  rw [ht,hx,hf.flow]
  simp [reflect,data,rev,sub_eq_add_neg,add_comm]

theorem unique (hp : 0 < P) (hf : Sol E P f) (hg : Sol E P g)
    (he : ∀ x, g (A,x) = f (A,x)) : g = f := by
  funext ⟨t,x⟩
  rcases le_total A t with h|h
  · exact unique_past hp hf hg he h _
  simpa [rev] using unique_past hp (reverse hf) (reverse hg) (A := -A)
    (fun x => by simp [rev,he x]) (neg_le_neg h) x

theorem slab_estimate (hp : 0 < P) (hf : Sol E P f) (A B : ℝ) :
    ∃ C > (0:ℝ), ∀ g, Sol E P g → ∀ e ≥ (0:ℝ), (∀ x ∈ Icc 0 P, ‖g (A,x)-f (A,x)‖ ≤ e) →
      ∀ t, |t-A| ≤ B → ∀ x, min ‖g (t,x)-f (t,x)‖ 1 ≤ C*e := by
  obtain ⟨k,hk,h⟩ := estimate hp hf A (A+B)
  obtain ⟨l,hl,u⟩ := estimate hp (reverse hf) (-A) (-A+B)
  refine ⟨max (exp (k*B)) (exp (l*B)),lt_max_of_lt_left (exp_pos _),fun g hg e he hi t ht x => ?_⟩
  rw [mul_comm]
  rcases le_total A t with hu|hu
  · apply (h g hg e he hi t ⟨hu, by linarith [le_trans (le_abs_self _) ht]⟩ x).trans
    exact mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((abs_le.mp ht).2) hk.le)).trans (le_max_left ..)) he
  have hv : -t - -A ≤ B := by linarith [(abs_le.mp ht).1]
  have ha := u _ (reverse hg) e he (fun x hx => by simpa [rev] using hi x hx)
    (-t) ⟨neg_le_neg hu,by linarith⟩ x
  simp only [rev,neg_neg] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hl.le)).trans (le_max_right ..)) he)

end
end Tidal.Stability
