import Tidal.Fresh.Match
import Tidal.Fresh.Transfer

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

/-- Countably many vanishing tests can be run on the same set of steps. -/
theorem combine (U : ℕ → ℕ → Set ℝ)
    (hu : ∀ j, ∀ d > 0, ∀ᶠ n in atTop, phase (U j n) ≤ ENNReal.ofReal d) :
    ∃ V : ℕ → Set ℝ, (∀ n, MeasurableSet (V n)) ∧
      (∀ d > 0, ∀ᶠ n in atTop, phase (V n) ≤ ENNReal.ofReal d) ∧
      ∀ j, ∀ᶠ n in atTop, U j n ⊆ V n := by
  let B := fun j : ℕ => exp (-1*j)
  let W := fun n j => if phase (U j n) ≤ ENNReal.ofReal (B j) then U j n else ∅
  have hw (j : ℕ) : ∀ᶠ n in atTop, W n j = U j n :=
    (hu j _ (exp_pos _)).mono fun _ h => if_pos h
  refine ⟨fun n => toMeasurable phase (⋃ j, W n j),fun _ => measurableSet_toMeasurable ..,?_,?_⟩
  · have hs : Summable B := exp_summable one_pos
    let F := fun n j => phase.real (W n j)
    have hb (n j) : ‖F n j‖ ≤ B j := by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F n j from measureReal_nonneg)]
      unfold F W
      split
      next h => exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le h
      rw [measureReal_empty]
      exact (exp_pos _).le
    have ht (j) : Tendsto (fun n => F n j) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun d hd => ?_
      filter_upwards [hw j,hu j (d/2) (half_pos hd)] with n hn h
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ F n j from measureReal_nonneg)]
      unfold F
      rw [hn]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hd).le h).trans_lt (half_lt_self hd)
    have hv := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0)
      hs ht (Eventually.of_forall hb)
    rw [tsum_zero] at hv
    intro d hd
    filter_upwards [hv.eventually_le_const hd] with n hn
    rw [measure_toMeasurable]
    have ht' : Summable (F n) := Summable.of_norm_bounded hs (hb n)
    refine (measure_iUnion_le _).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal hn))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) ht']
    exact ENNReal.tsum_le_tsum fun _ => (ofReal_measureReal (measure_ne_top phase _)).symm.le
  intro j
  filter_upwards [hw j] with n hn
  exact hn ▸ (subset_iUnion (W n) j).trans (subset_toMeasurable ..)

open Subsequence (Fits)

def endOf (u : ℕ → Bool) (p : ℕ) := fun j => u (p+j)

def Calm (u v : ℕ → Bool) (b : ℕ) (δ C : ℝ) :=
  ∀ n k f g, Fits n k f → Fits n k g →
    |misses u v f g k - k/2| ≤ δ*(n+(b:ℝ))+C*(n-(k:ℝ))

theorem schedule (U : ℕ → ℕ → Bool) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    ∃ V : ℕ → Set ℝ, (∀ n, MeasurableSet (V n)) ∧
      (∀ d > 0, ∀ᶠ n in atTop, phase (V n) ≤ ENNReal.ofReal d) ∧
      ∀ δ > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ y ∉ V n, Calm (U n) (bits y) (b n) δ C := by
  choose C hC hc using (fun j => vanishing (tol_pos j))
  let m := fun j i => ⌈tol j*b i⌉₊
  have ht (j) : Tendsto (m j) atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hb).const_mul_atTop (tol_pos j))
  let W := fun j n => exclude (tol j) (C j) (m j n) (U n)
  have hw (j) (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, phase (W j n) ≤ ENNReal.ofReal d :=
    ((ht j).eventually (hc j d hd)).mono fun _ h => h _
  obtain ⟨V,hm,hv,h⟩ := combine W hw
  refine ⟨V,hm,hv,fun δ hd => ?_⟩
  have htol : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := (htol.eventually_le_const hd).exists
  refine ⟨C j,hC j,?_⟩
  filter_upwards [h j] with n hn y hy a k f g hf hg
  have hg' : (k:ℝ) ≤ a := Nat.cast_le.mpr hg.size
  have hm' := mul_nonneg (hC j).le (sub_nonneg.mpr hg')
  rcases lt_or_ge a (m j n) with ha|ha
  · have he := Nat.lt_ceil.mp ha
    have ht : (a:ℝ) < δ*b n := he.trans_le (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
    refine (cap _ hg _).trans ?_
    linarith only [ht,hm',mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) a)]
  by_contra! he
  apply hy
  apply hn
  refine mem_iUnion.mpr ⟨a-m j n,?_⟩
  rw [Nat.sub_add_cancel ha]
  refine ⟨k,f,g,hf,hg,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg a),
    mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (b n))]

variable {E D : Set ℝ} {f : ℝ → ℝ} {l : ℝ}
theorem next_top (h : Echo.Uniform E f) (hl : l ∈ E)
    (hd : D ⊆ Ioi 0) (ht : ∀ ε ∈ D, l+ε ∈ E) :
    Tendsto (fun ε => splitAt (f l) (f (l+ε))) (𝓝[D] 0) atTop := by
  obtain ⟨L,hL,hc⟩ := Streak.comparison h
  have he : Tendsto (fun ε : ℝ => 2*ε) (𝓝[D] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h₁ : Tendsto id (𝓝[D] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa using h₁.const_mul (2:ℝ),?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < ε from hd hε)
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [self_mem_nhdsWithin,he.eventually (late (f l) hL N)] with ε hε hn
  have h₁ : 0 < ε := hd hε
  let y := f (l+ε)
  let n := splitAt (f l) y
  exact hn ⟨⟨n,word y (n+3)⟩,y,ε,hc l hl _ h₁ (ht _ hε),by linarith,rfl,rfl⟩

theorem tail (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) (hl : l ∈ E)
    (hm : MeasurableSet D) (hd : RightFull D) (hp : D ⊆ Ioi 0) (ht : ∀ ε ∈ D, l+ε ∈ E)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧
      ∀ δ > 0, ∃ C > 0, ∀ᶠ ε in 𝓝[U] 0,
        let n := splitAt (f l) (f (l+ε))
        Calm (endOf (bits (f l)) (n+3)) (endOf (bits (f (l+ε))) (n+3)) (b n) δ C := by
  obtain ⟨V,hv,ho,hv'⟩ := schedule (fun n => endOf (bits (f l)) (n+3)) hb
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := transfer h he hf hl hm hd hv ho
  refine ⟨U,hU,h₁,h₂,fun δ hδ => ?_⟩
  obtain ⟨C,hC,hc⟩ := hv' _ hδ
  refine ⟨C,hC,?_⟩
  have hn := (next_top h hl hp ht).mono_left (nhdsWithin_mono 0 hU)
  filter_upwards [hn.eventually hc,self_mem_nhdsWithin] with ε hε hy
  have he := hε _ (h₃ _ hy (ht _ (hU hy)))
  have ht' (x : ℝ) (n : ℕ) : endOf (bits x) n = bits (gaussMap^[n] x) :=
    funext (Subsequence.letter_tail _ _)
  dsimp only
  rw [ht' (f (l+ε))]
  exact he

end
end Tidal.Fresh
