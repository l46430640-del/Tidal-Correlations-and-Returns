import Tidal.Fluctuation.Concentration
import Tidal.Subsequence.Sensitivity

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Deviation Subsequence
open Mixing (I)
open scoped ENNReal Classical

/-! A matching samples each coordinate at most once. Each letter can
therefore affect the scores at no more than k retained starts. -/

abbrev Alphabet (k : ℕ) := Fin k → (ℕ × Bool) × (ℕ × Bool)
variable {n k m : ℕ} {s t : Finset ℕ} {f g : ℕ → ℕ} {F : Alphabet k → ℝ}

def onWord (F : Alphabet k → ℝ) (p : Pair) := F (readout (record k) p)

theorem word_meas (F : Alphabet k → ℝ) : Measurable (onWord F) :=
  (measurable_of_countable F).comp (record_label k).meas

theorem token_loss (x y : ℝ) : 0 ≤ loss x y := by unfold loss; split <;> norm_num

theorem word_change (hF : ∀ w, F w ∈ I) (x x' y y' : ℝ) :
    |onWord F (x,y)-onWord F (x',y')| ≤ hamming k x x'+hamming k y y' := by
  have h (x x' : ℝ) : (∀ i < k, token (gaussMap^[i] x) = token (gaussMap^[i] x')) ∨
      1 ≤ hamming k x x' := by
    by_cases he : ∀ i < k, token (gaussMap^[i] x) = token (gaussMap^[i] x')
    · exact .inl he
    right
    push Not at he
    obtain ⟨i,hi,he⟩ := he
    have ht := Finset.single_le_sum (s := Finset.range k)
      (f := fun j => loss (gaussMap^[j] x) (gaussMap^[j] x'))
      (fun _ _ => token_loss ..) (Finset.mem_range.mpr hi)
    rwa [loss,if_neg he] at ht
  have hm : |onWord F (x,y)-onWord F (x',y')| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [show 0 ≤ onWord F (x,y) from (hF _).1,
      show onWord F (x,y) ≤ 1 from (hF _).2,show 0 ≤ onWord F (x',y') from (hF _).1,
      show onWord F (x',y') ≤ 1 from (hF _).2]
  rcases h x x' with hx|hx
  · rcases h y y' with hy|hy
    · have he : readout (record k) (x,y) = readout (record k) (x',y') :=
        funext fun i => Prod.ext (hx _ i.isLt) (hy _ i.isLt)
      rw [onWord,onWord,he,sub_self,abs_zero]
      exact add_nonneg (hamming_nonneg ..) (hamming_nonneg ..)
    exact hm.trans (hy.trans (le_add_of_nonneg_left (hamming_nonneg ..)))
  exact hm.trans (hx.trans (le_add_of_nonneg_right (hamming_nonneg ..)))

theorem marked_hamming (hf : Fits n m f) (hk : k ≤ n) (x y : ℝ) :
    (∑ i ∈ Finset.range m, hamming k (gaussMap^[f i] x) (gaussMap^[f i] y)) ≤
      k*hamming (2*n) x y := by
  simp only [hamming,← Function.iterate_add_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range k, hamming (2*n) x y := by
      apply Finset.sum_le_sum
      intro j hj
      have h : Fits (2*n) m (fun i => j+f i) := by
        have ht := Finset.mem_range.mp hj
        exact ⟨fun _ _ hi => Nat.add_lt_add_left (hf.1 hi) _,
          fun i hi => by have := hf.2 _ hi; dsimp; omega⟩
      exact h.sample x y
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; rfl

theorem match_change (hF : ∀ w, F w ∈ I) (hk : k ≤ n) (hf : Fits n m f) (hg : Fits n m g)
    (x x' y y' : ℝ) :
    |total (onWord F) f g (x,y) m-total (onWord F) f g (x',y') m| ≤
      k*(hamming (2*n) x x'+hamming (2*n) y y') := by
  rw [total,total,← Finset.sum_sub_distrib,mul_add]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (add_le_add (marked_hamming hf hk x x') (marked_hamming hg hk y y'))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => word_change hF _ _ _ _

def scaled (n : ℕ) (s t : Finset ℕ) (F : Alphabet k → ℝ) (p : Pair) :=
  matched (onWord F) p n s t / (((2*n:ℕ):ℝ)*k)

theorem word_score (hF : ∀ w, F w ∈ I) (hk : 0 < k) (hn : k ≤ n)
    (hs : s ⊆ Finset.range n) (ht : t ⊆ Finset.range n) (he : s.card = t.card) :
    Sensitive (2*n) (1/((2*n:ℕ):ℝ)) (scaled n s t F) := by
  constructor
  · unfold scaled matched total sample
    exact (Finset.measurable_fun_sum (Finset.range s.card) fun i _ =>
      (word_meas F).comp (measurable_moves (indices n s i) (indices n t i))).div_const _
  · intro p
    have h (i : ℕ) : sample (onWord F) (indices n s) (indices n t) p i ∈ I := hF _
    unfold scaled matched total
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) (by positivity),
      div_le_one_of_le₀ ?_ (by positivity)⟩
    refine (Finset.sum_le_sum (s := Finset.range s.card) (fun i _ => (h i).2)).trans ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    have hl := (Finset.card_le_card hs).trans_eq (Finset.card_range _)
    exact (Nat.cast_le.mpr (show s.card ≤ 2*n by omega)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk))
  intro x x' y y'
  have hg : Fits n s.card (indices n t) := by rw [he]; exact fits_indices ht
  rw [scaled,scaled,← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(2*n:ℕ):ℝ)*k)]
  refine (div_le_div_of_nonneg_right (match_change hF hn (fits_indices hs) hg x x' y y')
    (by positivity)).trans_eq ?_
  have hN := hk.trans_le hn
  field_simp

def meanWord (F : Alphabet k → ℝ) := ∫ p, onWord F p ∂invariant

theorem expected_word (hF : ∀ w, F w ∈ I) (n : ℕ) (s t : Finset ℕ) :
    (∫ p, scaled n s t F p ∂invariant) = s.card * meanWord F / (((2*n:ℕ):ℝ)*k) := by
  let a i := moves (indices n s i) (indices n t i)
  have hp (i : ℕ) : MeasurePreserving (a i) invariant invariant :=
    (measurePreserving_gaussMap.iterate _).prod (measurePreserving_gaussMap.iterate _)
  have hi := (word_meas F).aestronglyMeasurable (μ := invariant)
  have hm (i : ℕ) : Integrable (onWord F ∘ a i) invariant :=
    ((hp i).integrable_comp hi).mpr (bounded (word_meas F) fun _ => hF _)
  have hv (i : ℕ) : (∫ p, (onWord F ∘ a i) p ∂invariant) = meanWord F := by
    rw [Function.comp_def,← integral_map (hp i).measurable.aemeasurable (f := onWord F)
      (by rwa [(hp i).map_eq]),(hp i).map_eq]
    rfl
  change (∫ p, (∑ i ∈ Finset.range s.card, (onWord F ∘ a i) p) /
    (((2*n:ℕ):ℝ)*k) ∂invariant) = _
  rw [integral_div,integral_finsetSum _ (fun i _ => hm i)]
  simp only [hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def rare (F : Alphabet k → ℝ) (δ : ℝ) (n : ℕ) (s t : Finset ℕ) :=
  {p | δ*n ≤ |matched (onWord F) p n s t-s.card*meanWord F|}

theorem fixed_tail (hk : 0 < k) {δ : ℝ} (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ s ⊆ Finset.range n, ∀ t ⊆ Finset.range n,
      s.card = t.card → ∀ F : Alphabet k → ℝ, (∀ w, F w ∈ I) →
        area (rare F δ n s t) ≤ ENNReal.ofReal (exp (-c*n)) := by
  obtain ⟨c,hc,h⟩ := exponential (show 0 < δ/(2*k) by positivity)
  refine ⟨2*c,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => by unfold id; omega) tendsto_id
  filter_upwards [ht.eventually h,eventually_ge_atTop k] with n hn hn' s hs t ht he F hF
  rw [show -(2*c)*n = -c*(↑(2*n:ℕ):ℝ) by push_cast; ring]
  refine (measure_mono ?_).trans (hn _ (word_score hF hk hn' hs ht he))
  intro p hp
  rw [rare,mem_ofPred_eq] at hp
  rw [deviates,mem_ofPred_eq,expected_word hF,scaled,← sub_div,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(2*n:ℕ):ℝ)*k)]
  have hN := hk.trans_le hn'
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hp
  push_cast
  field_simp
  exact le_rfl

end
end Tidal.Fluctuation
