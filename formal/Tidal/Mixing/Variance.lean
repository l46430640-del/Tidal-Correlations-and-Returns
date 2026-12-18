import Tidal.Mixing.Count

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

open Deviation
variable {A : Targets}

def error (A : Targets) (n : ℕ) (p : Pair) := hits A n p-mean A n

namespace Good
variable (h : Good A)
include h

theorem square (n : ℕ) :
    Integrable (fun p => hits A n p ^ 2) invariant ∧
    ∫ p, hits A n p^2 ∂invariant ≤ (mean A n)^2+321*mean A n := by
  induction n with
  | zero => simp [hits,mean]
  | succ n ih =>
    have hi := h.int_mul (h.int_hits n) n
    have he : (fun p => hits A (n+1) p ^ 2) = fun p =>
        hits A n p^2 + mark A n p + 2*(hits A n p*mark A n p) := by
      funext p
      have hx : mark A n p^2 = mark A n p := by
        by_cases hp : p ∈ event A n <;> simp [mark,hp]
      rw [hits,Finset.sum_range_succ,← hits,add_sq,hx]
      ring
    simp only [he]
    refine ⟨(ih.1.add (h.int_mark n)).add (hi.const_mul 2),?_⟩
    rw [integral_add (f := fun p => hits A n p^2 + mark A n p)
      (ih.1.add (h.int_mark n)) (hi.const_mul 2),integral_add ih.1 (h.int_mark n),
      integral_const_mul,h.rate,mean,Finset.sum_range_succ,← mean]
    linarith only [ih.2,h.pairs n,sq_nonneg (invariant.real (A n))]

theorem variance (n : ℕ) :
    Integrable (fun p => error A n p ^ 2) invariant ∧
    ∫ p, error A n p^2 ∂invariant ≤ 321*mean A n := by
  obtain ⟨hi,he⟩ := h.square n
  have ht := (h.int_hits n).const_mul (2*mean A n)
  have eq : (fun p => error A n p^2) = fun p =>
      hits A n p^2 - 2*mean A n*hits A n p + (mean A n)^2 := by
    funext p; unfold error; ring
  simp only [eq]
  refine ⟨(hi.sub ht).add (integrable_const _),?_⟩
  rw [integral_add (f := fun p => hits A n p^2 - 2*mean A n*hits A n p)
    (hi.sub ht) (integrable_const _),integral_sub hi ht,integral_const_mul,h.average]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

theorem tail_bound {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hm : 0 < mean A n) :
    invariant {p | δ*mean A n ≤ |error A n p|} ≤
      ENNReal.ofReal (321/δ^2*(1/mean A n)) := by
  obtain ⟨hi,he⟩ := h.variance n
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun p =>
    sq_nonneg (error A n p)) hi ((δ*mean A n)^2)
  rw [← ENNReal.ofReal_toReal (measure_ne_top invariant _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 321/δ^2*(1/mean A n) = 321*mean A n/(δ*mean A n)^2 by field_simp,
    le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top invariant _))
    (sq_nonneg _)).trans (ht.trans he)
  intro p hp
  exact (pow_le_pow_left₀ (mul_pos hδ hm).le hp 2).trans_eq (sq_abs _)

end Good

end
end Tidal.Mixing
