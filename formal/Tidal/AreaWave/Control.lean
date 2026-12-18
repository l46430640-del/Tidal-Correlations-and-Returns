import Tidal.AreaWave.Power

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}

variable {B K : ℝ}
namespace Slab
variable (h : Slab f U v) (ht : t ∈ U) (hr : |t| ≤ R)
  (s : Data f B) (hk : 1 ≤ K)
  (hm : ∀ r ∈ U, |r| ≤ R → ∀ x, d v (r,x) ≤ K ∧ ‖rays v (r,x)‖ ≤ K)
include h ht hr s hk hm

theorem magnitudes (x : ℝ) :
    |l v (t,x)| ≤ B+(2+2*K)*R ∧ |b v (t,x)| ≤ B+(2+2*K)*R := by
  have h₀ (i) : |v (0,x) i| ≤ B := by
    rw [h.row0]
    exact (norm_le_pi_norm _ _).trans (s.start.small.head x)
  have init (g : Scalar) (h0 : |g (0,x)| ≤ B)
      (h1 : ∀ r ∈ uIcc 0 t, ∃ y, HasDerivAt (fun r => g (r,x)) y r ∧ |y| ≤ 2+2*K) :
      |g (t,x)| ≤ B+(2+2*K)*R := by
    have hi := changing h1
    linarith [abs_sub_abs_le_abs_sub (g (t,x)) (g (0,x)),
      mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2+2*K)]
  constructor
  · refine init _ (h₀ 0) fun r hs => ?_
    obtain ⟨hu,hb⟩ := h.inner ht hr hs
    refine ⟨_,at_time (h.sm_l (p := (r,x)) hu) (h.Tl hu),?_⟩
    rw [abs_le]
    constructor <;> linarith [(hm r hu hb x).1,d_pos v (r,x)]
  refine init _ (h₀ 1) fun r hs => ?_
  obtain ⟨hu,hb⟩ := h.inner ht hr hs
  refine ⟨_,at_time (h.sm_b (p := (r,x)) hu) (h.Tb hu),?_⟩
  rw [abs_le]
  have he := (E_le _ _).trans (hm r hu hb x).2
  constructor <;> linarith [(hm r hu hb x).1,d_pos v (r,x),E_nonneg v (r,x)]

theorem lapse (x : ℝ) :
    |ang (l v) (t,x)| ≤ B+K^2*exp (B+(2+2*K)*R)*R := by
  have h₀ : |ang (l v) (0,x)| ≤ B := by
    have he : ang (l v) (0,x) = March.dx v (0,x) 0 :=
      (value (q := X) (h.sm_l (p := (0,x)) h.start)).unique (h.coord h.start X 0)
    rw [he]
    exact (norm_le_pi_norm _ _).trans (h.init_grad s.start x)
  let H := B+(2+2*K)*R
  have hp : 0 ≤ K := by linarith
  have he (r) (hs : r ∈ uIcc 0 t) :
      ∃ y, HasDerivAt (fun r => ang (l v) (r,x)) y r ∧ |y| ≤ K^2*exp H := by
    obtain ⟨hu,hb⟩ := h.inner ht hr hs
    refine ⟨_,at_time (second (h.sm_l (p := (r,x)) hu) X) (h.Tlx hu),?_⟩
    obtain ⟨hd,h₁⟩ := hm r hu hb x
    have hj : |J v (r,x)| ≤ K := by
      linarith [J_le v (r,x),E_le v (r,x)]
    have hl := (h.magnitudes hu hb s hk hm x).1
    have ha : ang (b v) (r,x) = -J v (r,x)/a v (r,x) := by
      rw [eq_div_iff (a_pos ..).ne',mul_comm]
      exact eq_neg_of_add_eq_zero_left (h.propagate (h.momentum s) hu x)
    rw [ha,abs_mul,abs_div,abs_neg,abs_of_pos (a_pos ..),a,div_eq_mul_inv,← exp_neg,
      abs_of_pos (d_pos ..),sq,mul_assoc]
    have hx : -l v (r,x) ≤ H := (neg_le_abs _).trans hl
    gcongr
  have hi := changing he
  linarith [abs_sub_abs_le_abs_sub (ang (l v) (t,x)) (ang (l v) (0,x)),
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ K^2*exp H)]

theorem velocity (x : ℝ) :
    ‖March.dx (equations.V ∘ v) (t,x)‖ ≤
      exp (B+(2+2*K)*R)*(B+K^2*exp (B+(2+2*K)*R)*R) := by
  have h₁ : 0 ≤ B := by linarith [s.start.size]
  have h₂ : 0 ≤ R := (abs_nonneg _).trans hr
  have ha := (value (q := X) (h.sm_l (p := (t,x)) ht)).exp
  have he : |exp (l v (t,x))*ang (l v) (t,x)| ≤
      exp (B+(2+2*K)*R)*(B+K^2*exp (B+(2+2*K)*R)*R) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (h.magnitudes ht hr s hk hm x).1))
      (h.lapse ht hr s hk hm x) (abs_nonneg _) (exp_pos _).le
  have hd := comp_coord
    ((equations.velocity.differentiable (by simp) _).comp (t,x) (h.toSolves.d ht)) X
  let y := exp (l v (t,x))*ang (l v) (t,x)
  have hh : March.dx (equations.V ∘ v) (t,x) = ![0,0,-y,y,-y,y] := by
    funext i
    fin_cases i
    · exact (hd 0).unique (Along.const ..)
    · exact (hd 1).unique (Along.const ..)
    · exact (hd 2).unique ha.neg
    · exact (hd 3).unique ha
    · exact (hd 4).unique ha.neg
    · exact (hd 5).unique ha
  rw [hh]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i <;> simp only [Fin.reduceFinMk,Matrix.cons_val,Real.norm_eq_abs,abs_zero,abs_neg,y] <;>
    first | exact he | positivity

theorem magnitude (x : ℝ) :
    ‖v (t,x)‖ ≤ B+(2+2*K)*R+K+1 := by
  have h₁ : 0 ≤ B := by linarith [s.start.size]
  have h₂ : 0 ≤ R := (abs_nonneg _).trans hr
  have h₃ : 0 ≤ K := by linarith
  have hd (i) : rays v (t,x) i ≤ K := (le_abs_self _).trans
    ((norm_le_pi_norm (rays v (t,x)) i).trans (hm t ht hr x).2)
  have hn := hd 0
  have hm' := hd 1
  simp only [rays,Matrix.cons_val] at hn hm'
  have ha : 0 ≤ (2+2*K)*R := by positivity
  have hb : |v (t,x) 0| ≤ _ := (h.magnitudes ht hr s hk hm x).1
  have hc : |v (t,x) 1| ≤ _ := (h.magnitudes ht hr s hk hm x).2
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_cases hi : i = 0 ∨ i = 1
  · rcases hi with rfl|rfl <;> linarith
  have he : (v (t,x) i)^2 ≤ K := by
    fin_cases i <;> simp at hi ⊢ <;>
      linarith [sq_nonneg (v (t,x) 2),sq_nonneg (v (t,x) 3),
        sq_nonneg (v (t,x) 4),sq_nonneg (v (t,x) 5)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (v (t,x) i-1),sq_nonneg (v (t,x) i+1)]

end Slab

theorem controlled (s : Data f B) : March.Controlled equations 1 0 f := by
  intro R hR
  obtain ⟨K,hK,h⟩ := powers s R
  let H := B+(2+2*K)*R
  let C := max (H+K+1) (exp H*(B+K^2*exp H*R))
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro U v g t ht hr x
  rw [sub_zero] at hr
  exact ⟨(Slab.magnitude g ht hr s hK (h g) x).trans
    ((le_max_left ..).trans (le_max_right ..)),(Slab.velocity g ht hr s hK (h g) x).trans
    ((le_max_right ..).trans (le_max_right ..))⟩

theorem global_wave (s : Data f B) :
    ∃ v, Slab f univ v ∧ ∀ p, constraint v p = 0 := by
  obtain ⟨v,hv⟩ := March.global_solution s.start.smooth one_pos s.start.repeats (controlled s)
  have h : Slab f univ v := hv
  exact ⟨v,h,fun p => h.propagate (h.momentum s) (mem_univ p.1) p.2⟩

end
end Tidal.AreaWave
