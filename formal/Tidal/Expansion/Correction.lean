import Tidal.Expansion.Leading
import Tidal.Science.Background

open Real
namespace Tidal.Expansion
noncomputable section
open Turn Tidal.Frame Vacuum
-- On the unperturbed solution this obstruction occurs arbitrarily close
-- to each zero, so it is not an effect of looking outside the pulse.
theorem background {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ}
    (p : Letter.Family δ d C σ l c u D) (i : ℕ) (hd : cos x ≠ cos y) (hn : sin x ≠ 0) :
    let a := p.f 0
    let g := (p.world 0).g
    ∀ t ∈ Set.Ioo (a.z i) (a.z (i+1)), ∀ A B v : ℝ, A*B = v^2 →
      ¬(fits (actualExpansion g a.o t x) (tilt (a.o.s t) x) A B v ∧
        fits (actualExpansion g a.o t y) (tilt (a.o.s t) y) A B v) := by
  intro a g t ht A B v hv
  have h := (a.starts i).trans ht.1.le
  have hs := right_ne_zero_of_mul ((a.chain i).inside t ht).ne'
  exact notExact (p.world 0).regular h hs ((p.unperturbed h x).point h)
    ((p.unperturbed h y).point h) hd hn hv

private theorem exactMoments {M : Three} {t h a b v : ℝ} (ht : t ≠ 0)
    (f : spectrumFits (t⁻¹ • M) (v*h) a b 0) : fits M h (t*a) (t*b) (t*v) := by
  obtain ⟨H,σ,e⟩ := f
  have he (i) : H.eigenvalues (σ i) = ![v*h,a-v*h,b-v*h] i :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (e i))
  have hs : ((t⁻¹ • M)^2).trace = ∑ i, H.eigenvalues i ^ 2 := by
    conv_lhs => rw [H.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
    simp [sq, Matrix.diagonal_mul_diagonal]
  have hr := H.trace_eq_sum_eigenvalues
  rw [← Equiv.sum_comp σ (fun i => H.eigenvalues i ^ 2),Fin.sum_univ_three,he,he,he,
    smul_pow,Matrix.trace_smul,smul_eq_mul] at hs
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hr
  rw [← Equiv.sum_comp σ (fun i => H.eigenvalues i),Fin.sum_univ_three,he,he,he,Matrix.trace_smul,
    smul_eq_mul] at hr
  simp at hr hs
  field_simp at hr hs
  constructor
  · linear_combination hr
  linear_combination hs

/-- The zero-error version of the comparison fails in the unperturbed metric
at any two such distinct labels between consecutive zeros. -/
theorem noExactSpectrum {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ}
    (p : Letter.Family δ d C σ l c u D) (i : ℕ) (hd : cos x ≠ cos y) (hn : sin x ≠ 0) :
    let a := p.f 0
    let g := (p.world 0).g
    ∀ t ∈ Set.Ioo (a.z i) (a.z (i+1)), ∀ H : ℝ, H ≠ 0 → ∀ A B v : ℝ, A*B = v^2 →
      ¬(spectrumFits (H⁻¹ • actualExpansion g a.o t x) (v*tilt (a.o.s t) x) A B 0 ∧
        spectrumFits (H⁻¹ • actualExpansion g a.o t y) (v*tilt (a.o.s t) y) A B 0) := by
  rintro a g t ht H hH A B v hv ⟨hx,hy⟩
  apply background p i hd hn t ht (H*A) (H*B) (H*v)
  · linear_combination H^2*hv
  exact ⟨exactMoments hH hx,exactMoments hH hy⟩

end
end Tidal.Expansion
