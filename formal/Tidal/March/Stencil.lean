import Tidal.March.Slope

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Lax--Friedrichs steps with mesh L·|τ|, formed on smooth
periodic functions rather than a spatial lattice. -/

variable {ι : Type} [Fintype ι]

structure Law (ι : Type) [Fintype ι] where
  V : Vec ι → Vec ι
  F : Vec ι → Vec ι
  velocity : ContDiff ℝ ∞ V
  force : ContDiff ℝ ∞ F

abbrev Row (ι : Type) := ℝ → Vec ι

def center (h : ℝ) (f : Row ι) := (1/2:ℝ) • (sec h f + sec (-h) f)

def bias (h L : ℝ) (f : Row ι) := (L/2) • (sec h f - sec (-h) f)

def rate (E : Law ι) (h L : ℝ) (f : Row ι) :=
  (E.F ∘ f + bias h L f) - (E.V ∘ f)*center h f

def update (E : Law ι) (L τ : ℝ) (f : Row ι) :=
  f + τ • rate E (τ*L) L f

variable {E : Law ι} {f : Row ι} {k : ℕ} {B M h L τ R : ℝ}

theorem center_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (center h f) :=
  contDiff_const.smul ((sec_smooth hf _).add (sec_smooth hf _))

theorem bias_smooth (hf : ContDiff ℝ ∞ f) (h L : ℝ) : ContDiff ℝ ∞ (bias h L f) :=
  contDiff_const.smul ((sec_smooth hf _).sub (sec_smooth hf _))

theorem rate_smooth (hf : ContDiff ℝ ∞ f) (E : Law ι) (h L : ℝ) :
    ContDiff ℝ ∞ (rate E h L f) :=
  ((E.force.comp hf).add (bias_smooth hf _ _)).sub
    ((E.velocity.comp hf).mul (center_smooth hf _))

theorem update_smooth (hf : ContDiff ℝ ∞ f) (E : Law ι) (L τ : ℝ) :
    ContDiff ℝ ∞ (update E L τ f) :=
  hf.add (contDiff_const.smul (rate_smooth hf _ _ _))

theorem center_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x h : ℝ) :
    iteratedDeriv k (center h f) x = center h (iteratedDeriv k f) x := by
  have hs : ContDiff ℝ ∞ (sec h f + sec (-h) f) := (sec_smooth hf _).add (sec_smooth hf _)
  rw [center,iteratedDeriv_const_smul (grade hs k x),iteratedDeriv_add
    (grade (sec_smooth hf h) k x) (grade (sec_smooth hf (-h)) k x),sec_eq hf,sec_eq hf]
  rfl

theorem bias_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x h L : ℝ) :
    iteratedDeriv k (bias h L f) x = bias h L (iteratedDeriv k f) x := by
  have hs : ContDiff ℝ ∞ (sec h f - sec (-h) f) := (sec_smooth hf _).sub (sec_smooth hf _)
  rw [bias,iteratedDeriv_const_smul (grade hs k x),iteratedDeriv_sub
    (grade (sec_smooth hf h) k x) (grade (sec_smooth hf (-h)) k x),sec_eq hf,sec_eq hf]
  rfl

theorem center_bound (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ B) (x : ℝ) (hh : h ≠ 0) :
    ‖iteratedDeriv k (center h f) x‖ ≤ B := by
  have h1 := sec_bound hf hb x hh
  have h2 := sec_bound hf hb x (neg_ne_zero.mpr hh)
  rw [sec_eq hf] at h1 h2
  rw [center_eq hf,center,Pi.smul_apply,Pi.add_apply,norm_smul,Real.norm_eq_abs,abs_of_pos
    (by norm_num : (0:ℝ) < 1/2)]
  nlinarith [norm_add_le (sec h (iteratedDeriv k f) x) (sec (-h) (iteratedDeriv k f) x)]

theorem update_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (update E L τ f) x = iteratedDeriv k f x +
      τ • iteratedDeriv k (rate E (τ*L) L f) x := by
  have hs : ContDiff ℝ ∞ (τ • rate E (τ*L) L f) :=
    contDiff_const.smul (rate_smooth hf _ _ _)
  rw [update,iteratedDeriv_add (grade hf k x) (grade hs k x),
    iteratedDeriv_const_smul (grade (rate_smooth hf _ _ _) k x)]

def advect (v : Vec ι) (h L : ℝ) (f : Row ι) (x : ℝ) :=
  bias h L f x - v*center h f x

theorem average (v : Vec ι) (hL : 0 < L) (hτ : τ ≠ 0) (x : ℝ) (i : ι) :
    (f x + τ • advect v (τ*L) L f x) i =
      (L-v i)/(2*L)*f (x+τ*L) i + (L+v i)/(2*L)*f (x+-(τ*L)) i := by
  simp only [advect,bias,center,sec,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    Pi.mul_apply,smul_eq_mul]
  field_simp
  ring

theorem maximum (v : Vec ι) (hL : 0 < L) (hτ : τ ≠ 0) (hv : ‖v‖ ≤ L)
    (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) (x : ℝ) :
    ‖f x + τ • advect v (τ*L) L f x‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  have hi := abs_le.mp (show |v i| ≤ L from (norm_le_pi_norm _ _).trans hv)
  have ha := div_nonneg (sub_nonneg.mpr hi.2) (by positivity : 0 ≤ 2*L)
  have hc := div_nonneg (by linarith : 0 ≤ L+v i) (by positivity : 0 ≤ 2*L)
  have hd (y) : |f y i| ≤ B := (norm_le_pi_norm _ _).trans (hb y)
  rw [average _ hL hτ,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hd _) ha)
    (mul_le_mul_of_nonneg_left (hd _) hc)).trans
  exact le_of_eq (by field_simp; ring)

def term (E : Law ι) (h : ℝ) (f : Row ι) (k : ℕ) (x : ℝ) (j : ℕ) :=
  (k.choose (j+1) : Vec ι)*iteratedDeriv (j+1) (E.V ∘ f) x*
    iteratedDeriv (k-(j+1)) (center h f) x

def remainder (E : Law ι) (h : ℝ) (f : Row ι) (k : ℕ) (x : ℝ) :=
  iteratedDeriv k (E.F ∘ f) x - ∑ j ∈ Finset.range k, term E h f k x j

theorem rate_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (rate E h L f) x =
      advect (E.V (f x)) h L (iteratedDeriv k f) x + remainder E h f k x := by
  have ha : ContDiff ℝ ∞ (E.F ∘ f + bias h L f) :=
    (E.force.comp hf).add (bias_smooth hf _ _)
  have hb : ContDiff ℝ ∞ ((E.V ∘ f)*center h f) :=
    (E.velocity.comp hf).mul (center_smooth hf _)
  rw [rate,iteratedDeriv_sub (grade ha k x) (grade hb k x),iteratedDeriv_add
    (grade (E.force.comp hf) k x) (grade (bias_smooth hf _ _) k x),bias_eq hf,
    iteratedDeriv_mul (grade (E.velocity.comp hf) k x) (grade (center_smooth hf _) k x),
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Function.comp_apply,
    Nat.sub_zero,advect,remainder,term,center_eq hf]
  abel

theorem advance (hf : ContDiff ℝ ∞ f) (x : ℝ) (hL : 0 < L) (hτ : τ ≠ 0)
    (hv : ‖E.V (f x)‖ ≤ L) (hB : 0 ≤ B) (hb : ∀ y, ‖iteratedDeriv k f y‖ ≤ B)
    (hr : ‖remainder E (τ*L) f k x‖ ≤ R) :
    ‖iteratedDeriv k (update E L τ f) x‖ ≤ B+|τ| * R := by
  rw [update_eq hf,rate_eq hf,smul_add,← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (maximum _ hL hτ hv hB hb x)
    (by rw [norm_smul,Real.norm_eq_abs]; gcongr))

end
end Tidal.March
