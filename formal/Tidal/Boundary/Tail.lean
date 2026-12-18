import Tidal.Crossover.First

open Set Filter Topology Real
namespace Tidal.Boundary
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped Classical ENNReal

/-! Finite resolution near the first unequal bit. The number of new
bits, rather than the entire record length, sets the averaging scale. -/
variable {x y δ B L : ℝ} {k g N : ℕ} {Y : ℝ → ℝ} {D : Set ℝ}

theorem after (ha : Bits x y k) (hg : k ≤ g) (hd : 0 ≤ δ)
    (ht : ∀ n ≥ span B k, |diagSum error (shifted x y k) n| ≤ δ*n)
    (hn : g ≤ N) :
    |count x y N - ((N:ℝ)-g)/2| ≤ δ*((N:ℝ)-g) + span B k + (δ+1)*((g:ℝ)-k) := by
  have hk := hg.trans hn
  have hl : |diagSum error (shifted x y k) (N-k)| ≤ δ*((N-k:ℕ):ℝ)+span B k := by
    rcases le_total (N-k) (span B k) with h|h
    · exact ((short_tail ..).trans (Nat.cast_le.mpr h)).trans (le_add_of_nonneg_left (by positivity))
    exact (ht _ h).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [sum_error,← count_add ha,Nat.add_sub_of_le hk,Nat.cast_sub hk] at hl
  have he : (k:ℝ) ≤ g := Nat.cast_le.mpr hg
  rw [abs_le] at hl ⊢
  constructor <;> linarith

theorem excess (p : Track x Y D) (hδ : 0 < δ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ N : ℕ, gap x (Y ε) ≤ N →
      let j := (N:ℝ) - gap x (Y ε)
      |count x (Y ε) N - j/2| ≤ δ*j+K*log (m ε) := by
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).exists
  change tol i < δ at hi
  obtain ⟨B,hB,hb⟩ := p.tail i
  obtain ⟨C,hC,hc⟩ := p.locate
  refine ⟨2*B+1+(δ+1)*(2*C+1),by positivity,?_⟩
  filter_upwards [p.common,hb,hc,p.base.logs.filter_mono (nhdsWithin_mono 0 p.positive)]
    with ε he hv h hg N hn
  let k := depth x ε
  have hk := h.1.1
  have hs := after (k := k) (fun i hi => he.2 i (by omega)) hk hδ.le
    (fun n hr => (hv n hr).trans (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg n))) hn
  have ht (b : ℝ) (hb : 0 < b) : (span b k:ℝ) ≤ (2*b+1)*log (m ε) := by
    linarith only [(span_bounds hb.le k).2, hg.1,mul_le_mul_of_nonneg_left hg.2 hb.le]
  have hc : (gap x (Y ε):ℝ)-k ≤ (2*C+1)*log (m ε) := by
    have hu : (gap x (Y ε):ℝ) ≤ k + (span C k:ℝ) := by exact_mod_cast h.1.2
    linarith only [ht C hC,hu]
  dsimp only
  exact hs.trans (by linarith only [ht B hB,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ δ+1)])

theorem fresh (p : Track x Y D) (hδ : 0 < δ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ N : ℕ, K*log (m ε) ≤ (N:ℝ)-gap x (Y ε) →
      |count x (Y ε) N/((N:ℝ)-gap x (Y ε))-1/2| ≤ δ := by
  obtain ⟨K,hK,he⟩ := excess p (half_pos hδ)
  have hk := div_pos hK (half_pos hδ)
  refine ⟨K/(δ/2),hk,?_⟩
  filter_upwards [he,p.base.logs.filter_mono (nhdsWithin_mono 0 p.positive)] with ε he hp N hn
  have hl : 0 < log (m ε) := one_pos.trans_le hp.1
  have hx := (mul_pos hk hl).trans_le hn
  have hg := Nat.cast_le.mp (sub_nonneg.mp hx.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos hδ)] at hn
  have hc := he N hg
  dsimp only at hc
  rw [show count x (Y ε) N/((N:ℝ)-gap x (Y ε))-1/2 =
    (count x (Y ε) N-((N:ℝ)-gap x (Y ε))/2)/((N:ℝ)-gap x (Y ε)) by field_simp,
    abs_div,abs_of_pos hx,div_le_iff₀ hx]
  linarith only [hc,hn]

theorem gap_top (p : Track x Y D) : Tendsto (fun ε => gap x (Y ε)) (𝓝[D] 0) atTop := by
  obtain ⟨_,_,hh⟩ := p.locate
  exact tendsto_atTop_mono' _ (hh.mono fun _ h => h.1.1)
    ((depth_top x).mono_left (nhdsWithin_mono 0 p.positive))

theorem paid (hg : First (differs x y) g) (N : ℕ) :
    0 ≤ count x y N ∧ count x y N ≤ max ((N:ℝ)-g) 0 := by
  have ha : Bits x y g := fun i hi => not_ne_iff.mp (hg.2 _ hi)
  rcases le_total N g with h|h
  · rw [count_zero ha h,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    exact ⟨le_rfl,le_rfl⟩
  rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h)),← Nat.cast_sub h]
  have he := count_add ha (N-g)
  rw [Nat.add_sub_of_le h] at he
  rw [he,diagSum]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    unfold mismatch
    split <;> simp
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp)
  intro i hi
  unfold mismatch
  split <;> simp

end
end Tidal.Boundary
