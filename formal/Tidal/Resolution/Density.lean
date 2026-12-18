import Tidal.Resolution.Adjacent
import Tidal.Resolution.Test

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal
open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

variable {A : Set ℝ} {x : ℝ}

theorem denom_top (x : ℝ) : Tendsto (Q x) atTop atTop := by
  apply (Q_mono x).tendsto_atTop_atTop
  intro b
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop b)).exists
  refine ⟨_,le_trans ?_ (Q_growth x 0 j)⟩
  simpa [Q,gaussDenoms] using hj

theorem diameter (x : ℝ) (n : ℕ) : len x n ≤ 1/(Q x n)^2 := by
  have hh := (log_len x n).1
  rw [← log_le_log_iff (len_pos _ _) (by have := Q_pos x n; positivity),
    one_div,log_inv,log_pow,Nat.cast_ofNat]
  linarith

theorem radii (hx : Point x) : Tendsto (fun n => radius x n (digit x n)) atTop (𝓝[>] 0) := by
  have hl := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (denom_top x)).const_div_atTop 4
  have hn (n : ℕ) : (1:ℝ) ≤ digit x n := by
    rw [← hx.nat_digit]
    exact_mod_cast (digits x n).property
  have hp (n : ℕ) : 0 < radius x n (digit x n) := by
    have he := len_pos x n
    have hd := zero_lt_one.trans_le (hn n)
    unfold radius
    positivity
  refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (hp n).le) (fun n => ?_) hl,
    .of_forall hp⟩
  refine (div_le_self (show 0 ≤ 4*len x n by have := len_pos x n; positivity)
    (one_le_pow₀ (hn n))).trans ?_
  change 4*len x n ≤ 4/(Q x n)^2
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (diameter x n) (by norm_num : (0:ℝ)≤4)

theorem density (hA : MeasurableSet A) :
    ∀ᵐ x ∂volume.restrict A, Point x → ∀ᶠ n in atTop,
      let d := digit x n
      let w := (word x n).val
      ∃ u ∈ Ioo (0:ℝ) 1, graft w [d] u ∈ A ∧ graft w [d+1] u ∈ A := by
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hA.compl
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem hA] with x hh ha hx
  rw [Set.indicator_of_notMem (not_not.mpr ha : x ∉ Aᶜ)] at hh
  have hp : (0:ℝ≥0∞) < ENNReal.ofReal (1/384) := by positivity
  filter_upwards [(hh.comp (radii hx)).eventually_lt_const hp] with n hn
  let d := digit x n
  let w := (word x n).val
  have h₁ : 1 ≤ d := by unfold d; rw [← hx.nat_digit]; exact (digits x n).property
  have h₂ : 0 < radius x n d := by unfold radius; have := len_pos x n; positivity
  have hu : volume (closedBall x (radius x n d)) ≠ 0 := by
    rw [Real.volume_closedBall]; positivity
  have hv : volume (closedBall x (radius x n d)) ≠ ⊤ := by
    rw [Real.volume_closedBall]; finiteness
  have he (e) (he : e ∈ Icc d (d+1)) :
      volume (Echo.omitted A w [e]) < 1/2 :=
    lt_of_not_ge fun h => ((ENNReal.div_lt_iff (.inl hu) (.inl hv)).mp hn).not_ge
      (loss hA hx rfl h₁ he h)
  have hm := (measure_union_le _ _).trans_lt ((ENNReal.add_lt_add
    (he d ⟨le_rfl,by omega⟩) (he (d+1) ⟨by omega,le_rfl⟩)).trans_eq (ENNReal.add_halves _))
  dsimp only
  by_contra! h
  have hf : Ioo (0:ℝ) 1 ⊆ Echo.omitted A w [d] ∪ Echo.omitted A w [d+1] := by
    intro u ht
    by_cases hu : graft w [d] u ∈ A
    · exact .inr ⟨ht,h _ ht hu⟩
    exact .inl ⟨ht,hu⟩
  have ht := (measure_mono (μ := volume) hf).trans_lt hm
  simp at ht

def Swap (x y : ℝ) (n d : ℕ) :=
  ∃ w : List ℕ, w.length = n ∧ Legal w ∧
    ∃ u ∈ Ioo (0:ℝ) 1, x = graft w [d] u ∧ y = graft w [d+1] u

variable {r : ℕ → ℝ} {D : ℝ}

theorem pair (hA : MeasurableSet A) (hsub : A ⊆ Ioo (0:ℝ) 1) (ha : 0 < volume A)
    (hr : Scale r) (hs : ¬Summable r) (hD : 0 < D) (N : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ n ≥ N, ∃ d : ℕ, 3 ≤ d ∧ D/r n < d ∧ Swap x y n d := by
  have hu : volume.restrict A ≤ phase := Measure.restrict_mono hsub le_rfl
  have hx := (point_ae.filter_mono (ae_mono hu)).and
    (((exceed hr hs (show 0 < D+3 by positivity)).filter_mono (ae_mono hu)).and (density hA))
  have : NeZero (volume.restrict A) :=
    ⟨fun h => ha.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ univ) h)⟩
  obtain ⟨x,hp,hk,hi⟩ := hx.exists
  obtain ⟨n,hn,he,hg⟩ := (hk.and_eventually ((eventually_ge_atTop N).and (hi hp))).exists
  obtain ⟨u,hu,h₁,h₂⟩ := hg
  refine ⟨_,h₁,_,h₂,n,he,digit x n,?_,?_,(word x n).val,(word x n).property.1,
    (word x n).property.2,u,hu,rfl,rfl⟩
  · have hh : D+3 ≤ (D+3)/r n := le_div_self (by positivity) (hr n).1 (hr n).2
    exact_mod_cast (by linarith : (3:ℝ) ≤ digit x n)
  exact lt_trans (div_lt_div_of_pos_right (by linarith) (hr n).1) hn

end
end Tidal.Resolution
