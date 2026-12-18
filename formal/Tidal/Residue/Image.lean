import Tidal.Residue.Field

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

/-! A real family represents an element of the residue field when
it has subexponential growth and the given residue. Strict inequalities
pull back, and non-strict inequalities push forward. -/

structure Read {ι : Type} (s : Scale ι) (f : ι → ℝ) (x : s.K) : Prop where
  mod : s.Moderate f
  val : s.reduce ⟨_,mod⟩ = x

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}

namespace Read

theorem only (hf : Read s f x) (hg : Read s f y) : x = y :=
  hf.val.symm.trans hg.val

theorem congr (hf : Read s f x) (he : f =ᶠ[s.u] g) : Read s g x := by
  have he' : (f:s.G) = g := Germ.coe_eq.mpr he
  have hg : s.Moderate g := by rw [← he']; exact hf.mod
  exact ⟨hg,(congrArg s.reduce (Subtype.ext he')).symm.trans hf.val⟩

theorem le (hf : Read s f x) (hg : Read s g y) (he : ∀ᶠ i in s.u, f i ≤ g i) : x ≤ y := by
  rw [← hf.val,← hg.val]
  exact s.monotone (show (f:s.G) ≤ g from Germ.coe_le.mpr he)

theorem lt (hf : Read s f x) (hg : Read s g y) (he : x < y) : ∀ᶠ i in s.u, f i < g i := by
  apply Germ.coe_lt.mp
  exact lt_of_not_ge (fun h => he.not_ge (hg.le hf (Germ.coe_le.mp h)))

theorem add (hf : Read s f x) (hg : Read s g y) : Read s (fun i => f i+g i) (x+y) :=
  ⟨hf.mod.add hg.mod,(map_add s.reduce _ _).trans (congrArg₂ (·+·) hf.val hg.val)⟩

theorem mul (hf : Read s f x) (hg : Read s g y) : Read s (fun i => f i*g i) (x*y) :=
  ⟨hf.mod.mul hg.mod,(map_mul s.reduce _ _).trans (congrArg₂ (·*·) hf.val hg.val)⟩

theorem neg (hf : Read s f x) : Read s (fun i => -f i) (-x) :=
  ⟨s.ring.neg_mem hf.mod,(map_neg s.reduce _).trans (congrArg Neg.neg hf.val)⟩

theorem sub (hf : Read s f x) (hg : Read s g y) : Read s (fun i => f i-g i) (x-y) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (hf : Read s f x) (n : ℕ) : Read s (fun i => f i^n) (x^n) :=
  ⟨s.ring.pow_mem hf.mod n,(map_pow s.reduce _ n).trans (congrArg (·^n) hf.val)⟩

theorem zero (s : Scale ι) : Read s (fun _ => 0) 0 :=
  ⟨Scale.zero_small.moderate,map_zero s.reduce⟩

theorem one (s : Scale ι) : Read s (fun _ => 1) 1 :=
  ⟨Scale.one_moderate,map_one s.reduce⟩

theorem nat (s : Scale ι) (n : ℕ) : Read s (fun _ => n) n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero _
  | succ n ih => simp only [Nat.cast_succ]; exact ih.add (one _)

theorem two (s : Scale ι) : Read s (fun _ => 2) 2 := by simpa using nat s 2

theorem inv (hf : Read s f x) (hx : x ≠ 0) : Read s (fun i => (f i)⁻¹) x⁻¹ := by
  have hs : ¬ s.Small f := fun h => hx (hf.val.symm.trans (Scale.reduce_zero.mpr h))
  have hn : (f:s.G) ≠ 0 := fun he => hs (by rw [he]; exact Scale.zero_small)
  let a : s.ring := ⟨_,hf.mod⟩
  let b : s.ring := ⟨(f:s.G)⁻¹,Scale.not_small hs⟩
  have hh : a*b = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  refine ⟨Scale.not_small hs,?_⟩
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel₀ hx,← hf.val,← map_mul]
  exact (congrArg s.reduce hh).trans (map_one _)

theorem div (hf : Read s f x) (hg : Read s g y) (hy : y ≠ 0) :
    Read s (fun i => f i/g i) (x/y) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hy)

theorem nonneg (hf : Read s f x) (h : ∀ᶠ i in s.u, 0 ≤ f i) : 0 ≤ x := (zero s).le hf h
theorem positive (hf : Read s f x) (h : 0 < x) : ∀ᶠ i in s.u, 0 < f i := (zero s).lt hf h

theorem abs (hf : Read s f x) : Read s (fun i => |f i|) |x| := by
  rcases s.u.em (fun i => 0 ≤ f i) with h|h
  · rw [abs_of_nonneg (hf.nonneg h)]
    exact hf.congr (h.mono fun _ hi => (abs_of_nonneg hi).symm)
  have he := h.mono fun _ hi => (not_le.mp hi).le
  rw [abs_of_nonpos (hf.le (zero s) he)]
  exact hf.neg.congr (he.mono fun _ hi => (abs_of_nonpos hi).symm)

theorem eq (hf : Read s f x) (hg : Read s g y) (h : ∀ᶠ i in s.u, f i = g i) : x = y :=
  (hf.congr h).only hg

theorem nonzero (hf : Read s f x) (h : x ≠ 0) : ∀ᶠ i in s.u, f i ≠ 0 :=
  (hf.abs.positive (abs_pos.mpr h)).mono fun _ hi => abs_pos.mp hi

end Read

end
end Tidal.Residue
