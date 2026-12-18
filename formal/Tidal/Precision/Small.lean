import Tidal.Precision.Digits

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {M N : ι → Mat} {X : Three (Z s.K)} {f : ι → ℝ}

/-- A vanishing trace of the Hermitian square detects all the entries. -/
theorem vanish (h : Read s (fun i => Optics.weight (M i)) 0) : MRead s M 0 := by
  intro j k
  have hb : ∀ᶠ i in s.u, |‖M i j k‖| ≤ Optics.weight (M i) := by
    filter_upwards with i
    rw [abs_of_nonneg (norm_nonneg _),Optics.weight,Real.le_sqrt (norm_nonneg _) (pos _),
      ← Complex.normSq_eq_norm_sq,power]
    apply le_trans (b := ∑ l, Complex.normSq (M i j l))
    · exact Finset.single_le_sum (f := fun l => Complex.normSq (M i j l))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
    exact Finset.single_le_sum (f := fun j => ∑ l, Complex.normSq (M i j l))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  obtain ⟨x,hx⟩ := CRead.of_norm (squeezed h hb)
  have hn : Read s (fun i => Complex.normSq (M i j k)) 0 := by
    simpa only [Complex.normSq_eq_norm_sq,zero_pow (by decide : 2 ≠ 0)] using
      (squeezed h hb).pow 2
  exact show CRead s (fun i => M i j k) 0 from
    (by rwa [← (not_ne_iff.mp fun he => ((ns_pos.mpr he).ne' (hx.normSq.only hn)))])

theorem negligible (h : MRead s M X) (hf : Read s f 0)
    (he : ∀ᶠ i in s.u, Optics.weight (N i) ≤ f i * Optics.weight (M i)) : MRead s N 0 := by
  obtain ⟨_,ht,_⟩ := h.power.sqrt (.of_forall fun _ => pos _)
  have hx := hf.mul ht
  rw [zero_mul] at hx
  apply vanish
  refine squeezed hx (he.mono fun i hi => ?_)
  rw [abs_of_nonneg (show 0 ≤ Optics.weight (N i) from Real.sqrt_nonneg _)]
  exact hi

theorem trace_read (h : MRead s M X) :
    CRead s (fun i => Matrix.trace (M i)) (Matrix.trace X) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  exact (h 0 0).add ((h 1 1).add (h 2 2))

theorem special_read (h : MRead s M X) (hn : Matrix.trace (X^2) ≠ 0) :
    (∀ᶠ i in s.u, invariant (M i) ≠ 0) ∧
    CRead s (fun i => special (M i)) (6*Matrix.trace (X^3)^2/Matrix.trace (X^2)^3) := by
  have hi := trace_read (h.mul h)
  rw [← sq] at hi
  refine ⟨by simpa only [invariant,sq] using hi.nonzero hn,?_⟩
  have hc := trace_read ((h.mul h).mul h)
  rw [← sq,← pow_succ] at hc
  have hh := ((CRead.ofNat s 6).mul (hc.pow 2)).div (hi.pow 3) (pow_ne_zero _ hn)
  simpa only [special,pow_succ,pow_zero,one_mul] using! hh

theorem zero_norm {f : ι → ℂ} (h : CRead s f 0) :
    Read s (fun i => ‖f i‖) 0 := by
  obtain ⟨r,hr,_,he⟩ := h.norm
  simp only [ns_eq,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rwa [sq_eq_zero_iff.mp he] at hr

end
end Tidal.Precision
