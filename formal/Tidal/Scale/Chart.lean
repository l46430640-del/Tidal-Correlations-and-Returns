import Tidal.Section.Phase
import Tidal.Streak.Approach
import Tidal.Instant.Depth

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y l m A C σ : ℝ} {u : Flux.Base}

def error (A : ℝ) := 3*exp (-Flux.Xi A)
def coord (x : ℝ) := log (3+x)

theorem vanishing : Tendsto error atTop (𝓝 0) := by
  simpa using! (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Instant.xi_top)).const_mul 3

theorem coord_bounds (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    3*|coord x-coord y| ≤ |x-y| ∧ |x-y| ≤ 4*|coord x-coord y| := by
  have aux {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
      3*(coord b-coord a) ≤ b-a ∧ b-a ≤ 4*(coord b-coord a) := by
    have hp : 0 < 3+a := by linarith only [ha.1]
    have hq : 0 < 3+b := by linarith only [hb.1]
    have h := log_le_log hp (by linarith only [hab] : 3+a ≤ 3+b)
    have hu := log_le_sub_one_of_pos (div_pos hq hp)
    have hl := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hq.ne' hp.ne',div_sub_one hp.ne',le_div_iff₀ hp] at hu
    rw [log_div hp.ne' hq.ne',div_sub_one hq.ne',le_div_iff₀ hq] at hl
    unfold coord
    constructor
    · nlinarith only [hu,mul_nonneg (sub_nonneg.mpr h) ha.1]
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb.2)]
  have hc : MonotoneOn coord (Icc 0 1) :=
    fun _ ha _ _ he => log_le_log (by linarith [ha.1]) (by linarith)
  rcases le_total x y with he|he
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (hc hx hy he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact aux hx hy he
  rw [abs_of_nonneg (sub_nonneg.mpr (hc hy hx he)),abs_of_nonneg (sub_nonneg.mpr he)]
  exact aux hy hx he

def Calibrated (A σ : ℝ) (E : Set ℝ) (f : ℝ → ℝ) :=
  Streak.Sign σ ∧ error A ≤ 1/2 ∧ ∀ l ∈ E, Point (f l) ∧
    ∀ m ∈ E, |coord (f m)-coord (f l)-σ*(m-l)| ≤ error A * |m-l|

theorem reading (h : Selection.Family C σ u) (hl : l ∈ Selection.selected C σ u) :
    coord (Selection.record u l) = -log (Selection.z u l) := by
  rw [coord,(h.three hl).2,add_sub_cancel,one_div,log_inv]

theorem calibrated (C : ℝ) :
    ∀ᶠ A in atTop, ∀ (u : Flux.Base) σ, A ≤ u 0 → Selection.Family C σ u →
      Calibrated (u 0) σ (Selection.selected C σ u) (Selection.record u) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((Section.late (1/512) (8*C) (ν := 1) (α := 3/2) le_rfl (by norm_num) (by norm_num)).and
      (vanishing.eventually_le_const (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [eventually_ge_atTop B] with A hA u σ hT h
  have hm {l} (hl : l ∈ Selection.selected C σ u) : l ∈ Section.sheet (1/512) (8*C) σ u :=
    ⟨Section.include_domain C hl.1.1,hl.1.2⟩
  obtain ⟨ha,he⟩ := hB _ (hA.trans hT)
  refine ⟨h.sign,he,fun l hl => ⟨h.fiber.image _ hl,fun m hm' => ?_⟩⟩
  have hv := Section.initial (hm hl).1
  have hp : 0 < (Selection.datum u l) 0 := lt_of_lt_of_le (by norm_num) hv.time
  have hC : 0 < 8*C := by
    have := (Turn.State.hpos _).trans_le hv.energy
    simpa using (lt_div_iff₀ hp).mp this
  rw [reading h hm',reading h hl,show ∀ a b c : ℝ, -a- -b-c = -(a-b+c) by intros; ring,abs_neg]
  exact ha.isometry (by norm_num) hC h.sign (hm hl) (hm hm')

variable {E S : Set ℝ} {f : ℝ → ℝ}

namespace Calibrated

theorem restrict (h : Calibrated A σ E f) (hs : S ⊆ E) : Calibrated A σ S f :=
  ⟨h.1,h.2.1,fun _ hl => ⟨(h.2.2 _ (hs hl)).1,fun _ hm =>
    (h.2.2 _ (hs hl)).2 _ (hs hm)⟩⟩

theorem absolute (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E) :
    abs (|coord (f m)-coord (f l)| - |m-l|) ≤ error A * |m-l| := by
  have ht := (abs_abs_sub_abs_le_abs_sub _ _).trans ((h.2.2 _ hl).2 _ hm)
  rwa [abs_mul,show |σ| = 1 by rcases h.1 with rfl|rfl <;> norm_num,one_mul] at ht

theorem bounds (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E) :
    3/2*|m-l| ≤ |f m-f l| ∧ |f m-f l| ≤ 6*|m-l| := by
  obtain ⟨hb,ht⟩ := coord_bounds (Ioo_subset_Icc_self (h.2.2 _ hm).1.1)
    (Ioo_subset_Icc_self (h.2.2 _ hl).1.1)
  have hu := abs_le.mp ((h.absolute hl hm).trans
    (mul_le_mul_of_nonneg_right h.2.1 (abs_nonneg _)))
  constructor <;> linarith [abs_nonneg (m-l)]

theorem oriented (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E) (he : l < m) :
    0 < σ*(f m-f l) := by
  have hp := sub_pos.mpr he
  have hu := (h.2.2 _ hl).2 _ hm
  rw [abs_of_pos hp] at hu
  have ht := abs_le.mp (hu.trans (mul_le_mul_of_nonneg_right h.2.1 hp.le))
  have hv : ∀ x ∈ E, ∀ y ∈ E, coord (f x) < coord (f y) → f x < f y := by
    intro x hx y hy hf
    exact lt_of_not_ge fun hn => hf.not_ge (log_le_log (by linarith [(h.2.2 _ hy).1.1.1])
      (by linarith))
  rcases h.1 with rfl|rfl
  · rw [one_mul,sub_pos]
    exact hv _ hl _ hm (by linarith)
  rw [neg_one_mul,neg_sub,sub_pos]
  exact hv _ hm _ hl (by linarith)

end Calibrated

end
end Tidal.Scale
