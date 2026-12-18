import Tidal.Residue.Constant
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

/-! The same algebra for complex measurements. The complexification
requires only an ordered field; no completeness assumption is used. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Z (R : Type) [Field R] := QuadraticAlgebra R (-1) 0

instance nonsquare : Fact (∀ t : R, t^2 ≠ -1+0*t) :=
  ⟨fun t => by linarith [sq_nonneg t]⟩

abbrev cx {R : Type} [Field R] : R →+* Z R := algebraMap R (Z R)
abbrev ns {R : Type} [Field R] : Z R →* R := QuadraticAlgebra.norm

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ns_eq (z : Z R) : ns z = z.re^2+z.im^2 := by
  simp only [ns,QuadraticAlgebra.norm_def]
  ring

theorem ns_nonneg (z : Z R) : 0 ≤ ns z := by rw [ns_eq]; positivity

theorem ns_pos {z : Z R} : 0 < ns z ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  intro hz
  rw [ns_eq]
  by_contra! h
  apply hz
  ext <;> simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
  all_goals nlinarith [sq_nonneg z.re,sq_nonneg z.im]

structure CRead {ι : Type} (s : Scale ι) (f : ι → ℂ) (z : Z s.K) : Prop where
  re : Read s (fun i => (f i).re) z.re
  im : Read s (fun i => (f i).im) z.im

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}
variable {F G : ι → ℂ} {z w : Z s.K}

theorem Read.cast (h : Read s f x) : CRead s (fun i => (f i : ℂ)) (cx x) :=
  ⟨h,Read.zero s⟩

namespace CRead

theorem only (hf : CRead s F z) (hg : CRead s F w) : z = w :=
  QuadraticAlgebra.ext (hf.re.only hg.re) (hf.im.only hg.im)

theorem congr (hf : CRead s F z) (he : F =ᶠ[s.u] G) : CRead s G z :=
  ⟨hf.re.congr (he.mono fun _ h => congrArg Complex.re h),
   hf.im.congr (he.mono fun _ h => congrArg Complex.im h)⟩

theorem eq (hf : CRead s F z) (hg : CRead s G w) (he : F =ᶠ[s.u] G) : z = w :=
  (hf.congr he).only hg

theorem add (hf : CRead s F z) (hg : CRead s G w) : CRead s (fun i => F i+G i) (z+w) :=
  ⟨hf.re.add hg.re,hf.im.add hg.im⟩

theorem neg (hf : CRead s F z) : CRead s (fun i => -F i) (-z) := ⟨hf.re.neg,hf.im.neg⟩

theorem sub (hf : CRead s F z) (hg : CRead s G w) : CRead s (fun i => F i-G i) (z-w) :=
  ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩

theorem mul (hf : CRead s F z) (hg : CRead s G w) : CRead s (fun i => F i*G i) (z*w) := by
  constructor
  · simp only [Complex.mul_re,QuadraticAlgebra.re_mul,one_mul,neg_mul,← sub_eq_add_neg]
    exact (hf.re.mul hg.re).sub (hf.im.mul hg.im)
  simp only [Complex.mul_im,QuadraticAlgebra.im_mul,zero_mul,add_zero]
  exact (hf.re.mul hg.im).add (hf.im.mul hg.re)

theorem zero (s : Scale ι) : CRead s (fun _ => 0) 0 := ⟨Read.zero _,Read.zero _⟩
theorem one (s : Scale ι) : CRead s (fun _ => 1) 1 := ⟨Read.one _,Read.zero _⟩
theorem ofNat (s : Scale ι) (n : ℕ) [n.AtLeastTwo] : CRead s (fun _ => ofNat(n)) ofNat(n) :=
  ⟨Read.ofNat _ _,Read.zero _⟩

theorem pow (hf : CRead s F z) (n : ℕ) : CRead s (fun i => F i^n) (z^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem normSq (hf : CRead s F z) : Read s (fun i => Complex.normSq (F i)) (ns z) := by
  rw [ns_eq]
  simp only [Complex.normSq_apply,sq]
  exact (hf.re.mul hf.re).add (hf.im.mul hf.im)

theorem nonzero (hf : CRead s F z) (h : z ≠ 0) : ∀ᶠ i in s.u, F i ≠ 0 :=
  (hf.normSq.positive (ns_pos.mpr h)).mono fun _ he => Complex.normSq_pos.mp he

end CRead

theorem re_div (z w : Z R) : (z/w).re = (z.re*w.re+z.im*w.im)/ns w := by
  simp only [QuadraticAlgebra.re_div,ns]
  ring

theorem im_div (z w : Z R) : (z/w).im = (z.im*w.re-z.re*w.im)/ns w := by
  simp only [QuadraticAlgebra.im_div,ns]
  ring

theorem CRead.div (hf : CRead s F z) (hg : CRead s G w) (h : w ≠ 0) :
    CRead s (fun i => F i/G i) (z/w) := by
  have hn := (ns_pos.mpr h).ne'
  constructor
  · simp only [Complex.div_re,re_div,← add_div]
    exact ((hf.re.mul hg.re).add (hf.im.mul hg.im)).div hg.normSq hn
  simp only [Complex.div_im,im_div,← sub_div]
  exact ((hf.im.mul hg.re).sub (hf.re.mul hg.im)).div hg.normSq hn

theorem CRead.norm (hf : CRead s F z) :
    ∃ r, Read s (fun i => ‖F i‖) r ∧ 0 ≤ r ∧ r^2 = ns z := by
  obtain ⟨r,hr,he⟩ := (hf.normSq.congr (g := fun i => ‖F i‖^2)
    (.of_forall fun i => Complex.normSq_eq_norm_sq _)).of_square
  exact ⟨r,hr,hr.nonneg (.of_forall fun _ => norm_nonneg _),he⟩

theorem CRead.star (hf : CRead s F z) : CRead s (fun i => star (F i)) (star z) := by
  constructor
  · simp only [Complex.star_def,Complex.conj_re,QuadraticAlgebra.re_star,zero_mul,add_zero]
    exact hf.re
  exact hf.im.neg

end
end Tidal.Residue
