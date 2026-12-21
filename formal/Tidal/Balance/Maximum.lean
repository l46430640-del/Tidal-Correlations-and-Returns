import Tidal.Balance.Kernel

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Warning (error)
open Spelling (threshold peak_pos)
open Subsequence (firstYes)

variable {v : ℕ → Bool} {A : Set ℝ} {f g : ℝ → ℝ} {n j : ℕ} {e c x : ℝ}

theorem load_le (hf : Law f) (hg : Law g) (hA : MeasurableSet A)
    (he : ∀ x ∈ J, x ≠ median → x ∈ A → f x ≤ g x) : load f A ≤ load g A := by
  refine integral_mono_ae hf.int.integrableOn hg.int.integrableOn ?_
  filter_upwards [ae_restrict_of_ae inside,ae_restrict_of_ae (off 0 median),ae_restrict_mem hA]
    with x hx hm ha
  exact he x hx hm ha

theorem full (hA : MeasurableSet A) :
    1.073*phase.real (prepend true A) ≤ load pool (prepend true A) := by
  rw [← load_flat,transfer flat_law hA,transfer pool_law hA,← load_mul]
  exact load_le (flat_law.lift.mul (by norm_num)) pool_law.lift hA (fun _ hx _ _ => density hx)

theorem load_row (he : 1 ≤ e) (A : Set ℝ) :
    load (row e) A = 1/e^2*load (ray (1/e)) A := by
  have hi : row e = fun x => 1/e^2*ray (1/e) x := by
    ext x
    unfold ray row
    rw [show 1+1/e*x = (e+x)/e by field_simp,div_pow]
    field_simp
  rw [hi,load_mul]

theorem lift_row (he : 1 ≤ e) (hx : x ∈ J) :
    lift (row e) x = 1/e^2*squares (start x+1/e) := by
  have hs : 1 ≤ start x := by linarith [(start_range hx).1]
  refine ((row_law he).sum hs).unique ?_
  convert! (squares_sum (show 1 ≤ start x+1/e from hs.trans
    (le_add_of_nonneg_right (by positivity)))).mul_left (1/e^2) using 1
  ext i
  have : 0 < start x+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold row
  field_simp
  ring

def Entry (e c : ℝ) := (e = 1 ∧ c = 0.66) ∨ (e = 2 ∧ c = 0.194)

theorem Entry.one (he : Entry e c) : 1 ≤ e := by rcases he with h|h <;> linarith [h.1]
theorem Entry.pos (he : Entry e c) : 0 ≤ c := by rcases he with h|h <;> linarith [h.2]

theorem Entry.density (he : Entry e c) (hx : x ∈ J) (ht : median < x) :
    lift (row e) x ≤ c*lift pool x := by
  have ha := (start_range hx).1
  have hb : start x ≤ 3 := by
    norm_num [start,firstYes,ht.not_ge]
    linarith [hx.2]
  rw [lift_row he.one hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (series_lower ha) he.pos)
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using high_edge ha hb
  simpa only [show (1:ℝ)/2^2 = 1/4 by norm_num,show (1:ℝ)/2=0.5 by norm_num]
    using low_edge ha hb

private theorem single (he : Entry e c) :
    load (row e) (prepend true univ) ≤ c*load pool (prepend true univ) := by
  have he' := he.one
  have hm := Fluctuation.mark.1
  rw [load_row he.one,ray_first (show 1/e ∈ I from ⟨by positivity,(div_le_one (by positivity)).mpr he'⟩)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full MeasurableSet.univ) he.pos)
  rw [show prepend true univ = color true by ext; simp [prepend,color],color_width,
    ← Fluctuation.mark.2.2]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> field_simp <;> linarith [threshold.1.1]

theorem line_entry (he : Entry e c) (hj : 0 < j) (b : Bool) :
    load (row e) (line j b) ≤ c*load pool (line j b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [line,show 2*(k+1)-1=2*k+1 by omega,post_cons,
    show alternating 0 = true from rfl]
  by_cases hk : k = 0 ∧ b = false
  · obtain ⟨rfl,rfl⟩ := hk
    simpa [post_zero,follow] using single he
  let S := post (shift alternating) (2*k) (follow b)
  have hm : MeasurableSet S := post_meas _ _ (follow_meas _)
  rw [transfer (row_law he.one) hm,transfer pool_law hm,← load_mul]
  refine load_le (row_law he.one).lift (pool_law.lift.mul he.pos) hm (fun x hx hn ha => ?_)
  apply he.density hx
  apply lt_of_le_of_ne _ (Ne.symm hn)
  apply le_of_not_gt
  apply of_decide_eq_false
  change bit x = false
  by_cases h : k = 0
  · have hb : b = true := Bool.eq_true_of_not_eq_false (fun hh => hk ⟨h,hh⟩)
    simp only [S,h,hb,mul_zero,post_zero,follow,if_true] at ha
    exact ha
  exact ha.1 0 (by omega)

theorem row_loss (he : Entry e c) (h₀ : v 0 = true) (hv : v n = true)
    (hj : tally v (n+1) = j) (a b : Bool) :
    load (row e) (loss (row e) v (n+1) a b) ≤ c*error j := by
  have hp : 0 < j := hj ▸ last_pos hv
  have hr := row_past he.one
  rw [equalize hr hv,error_eq]
  apply (value_max hr h₀ hv hj).trans
  rw [value_eq,value_eq pool]
  have hi (b : Bool) := line_entry he hp b
  unfold line at hi
  linarith only [hi false,hi true]

theorem price_range (hj : 0 < j) :
    error j ∈ Icc (0.56*peak j) (0.661*peak j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hv : alternating (2*k) = true := by rw [Spelling.alternating,decide_eq_true_eq]; omega
  have hi := value_range pool_past hv
  let S := spell alternating (2*k+1)
  have hs : phase.real S = peak (k+1) := by
    rw [Spelling.exact_peak,show 2*(k+1)-1=2*k+1 by omega]
    rfl
  have hl : 1.073*phase.real S ≤ load pool S := by
    unfold S
    rw [Fresh.cons]
    exact full (Fresh.measurable_spell ..)
  have hu : load pool S ≤ 1.19*phase.real S := by
    apply pool_law.upper (Fresh.measurable_spell ..)
    intro x hx _
    unfold pool bank
    have := squares_anti (by norm_num : (1:ℝ) ≤ 3) (le_add_of_nonneg_right hx.1.le)
    have hb := (bounds (by norm_num : (2:ℝ) ≤ 3)).2
    norm_num [approx] at hb
    linarith
  rw [hs] at hl hu
  rw [error_eq,show 2*(k+1)-1=2*k+1 by omega]
  constructor <;> linarith only [hl,hu,hi.1,hi.2,peak_pos (k+1)]

theorem price_pos (hj : 0 < j) : 0 < error j :=
  lt_of_lt_of_le (mul_pos (by norm_num) (peak_pos j)) (price_range hj).1

end
end Tidal.Balance
