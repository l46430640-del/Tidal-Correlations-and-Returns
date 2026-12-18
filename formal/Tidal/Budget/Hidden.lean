import Tidal.Budget.Jump
import Tidal.Alert.Search

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover Letter
open Watch (time)
open Echo (splitAt)
open Alert (Rounded Found Common)

/-- A single stream can be reported by either site at every usable
mark through the first different length, including the mark itself.
The budget can vary at every sample. -/
def Hidden (A C d B η x y ε b : ℝ) :=
  let g := gap x y
  let n := splitAt x y
  2*log (m ε) ≤ (min g n:ℕ) ∧
  Alert.split Prod.fst x y g ∧ Alert.split Prod.snd x y n ∧
  ∀ a ≤ n, 2*log (m ε) ≤ a → ∀ M ≤ 2*Streak.level 1 ε+b,
    ∀ z ∈ ({x,y} : Set ℝ), ∀ P, Alert.Value A C d B η z a P →
      |gaussMap^[a] x-P| ≤ exp (-M)

variable {A C d B η x y ε b : ℝ} {a j : ℕ}

theorem Hidden.common (h : Hidden A C d B η x y ε b) (ha : a ≤ splitAt x y)
    (hm : 2*log (m ε) ≤ a) {M : ℝ} (hM : M ≤ 2*Streak.level 1 ε+b) :
    Common A C d B η x y M a :=
  ⟨_,h.2.2.2 a ha hm M hM⟩

theorem Hidden.reject (h : Hidden A C d B η x y ε b) (ha : a ≤ splitAt x y)
    (hm : 2*log (m ε) ≤ a) {M r s : ℝ} (hM : M ≤ 2*Streak.level 1 ε+b)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s)
    {α : Type} (f : Bool × ℕ → α) : ¬Found f r s (4*exp (-M)) j :=
  (h.common ha hm hM).impossible hr hs

variable {δ σ l t : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem Jumps.hidden (hj : Jumps (Selection.record u l)) (f : Family δ d C σ l t u D)
    (B : ℝ) (hη : 0 < η) (b v : ℝ) (hv : 0 < v) :
    ∃ r ∈ Ioo (0:ℝ) v, ∀ ε ∈ D, ε ∈ Ioo (r/2) r →
      Hidden (u 0) C (Data.margin d) B η (Selection.record u l) (phases u l D ε) ε b := by
  let x := Selection.record u l
  have z := f.selection.law
  obtain ⟨L,hL,hl⟩ := f.scales
  obtain ⟨_,hr,hx,hy⟩ := z.toShared.control
  have ht := m_top.mono_left (nhdsWithin_mono 0 z.positive)
  obtain ⟨K,hK,hb⟩ := Alert.ruler f hη B
  obtain ⟨ρ,hρ,hw⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hb.and (ht.eventually (eventually_ge_atTop (L+5)))).and
      (ht.eventually (Selection.log_dominated 1 (4*K))))
  obtain ⟨i,r,h₁,h₂⟩ := hj.intervals z.base.typical hL (b+L+5) _ (lt_min hv hρ)
  refine ⟨r,⟨h₁.1,h₁.2.trans_le (min_le_left ..)⟩,fun ε he hv => ?_⟩
  let y := phases u l D ε
  have hp : 0 < ε := z.positive he
  obtain ⟨⟨h₃,hm⟩,hk⟩ := hw (show ε ∈ Metric.ball 0 ρ ∩ D from ⟨by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact hv.2.trans (h₁.2.trans_le (min_le_right ..)),he⟩)
  have ax := hr.point _ hx
  have ay := hr.point _ (hy ε he)
  have hs := hl ε he
  have hn := sub_ne_zero.mp (abs_pos.mp ((exp_pos _).trans_le hs.1))
  have ht := (Alert.digit_clock ax ay hn hs hm).1
  obtain ⟨_,hi,hi'⟩ := h₂ ε hv
  have hle : splitAt x y ≤ i := by
    by_contra! h
    have ho : time x (i+1) ≤ time x (splitAt x y) :=
      mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono x h)) two_pos.le
    exact hi.not_ge (ho.trans ht)
  rw [pow_one] at hk
  have hlow (n) (hn : Alert.Clock x (m ε) K n) : 2*log (m ε) ≤ n := by
    have hw : time x n ≤ K*(n+log 2) := by
      simpa [time,Q,gaussDenoms,size] using hn.calm 0 n
    have hpos := zero_lt_one.trans_le hK
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hk,hw,(abs_le.mp hn.at_mark).1,le_mul_of_one_le_right hpos.le hn.large,
      mul_le_mul_of_nonneg_left Entropy.log_bounds.2 hpos.le]
  obtain ⟨H,_,hH⟩ := h₃.readings
  have hl' := hlow _ h₃.digits
  have hw := hH _ hl' le_rfl
  refine ⟨by rw [Nat.cast_min]; exact le_min (hlow _ h₃.bits) hl',hw.bits,hw.digits,
    fun a ha hv M hM w hz P hP => ?_⟩
  have ht' : time x a ≤ time x i :=
    mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono x (ha.trans hle))) two_pos.le
  have hv' := (hH a hv ha).samples _ hz _ hP
  rw [abs_sub_comm]
  apply le_trans _ (exp_le_exp.mpr (show time x a-m ε+(L+5) ≤ -M by linarith))
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact hv'.trans (exp_le_exp.mpr (by linarith only [Watch.time_nonneg x a,hm,hL]))
  have hu : Watch.Sampled x ε a (gaussMap^[a] x) := by simp [Watch.Sampled]; positivity
  exact (hs.contrast ax ay (h₃.agree.mono ha) hL le_rfl hm hu hv').2.2.1

end
end Tidal.Budget
