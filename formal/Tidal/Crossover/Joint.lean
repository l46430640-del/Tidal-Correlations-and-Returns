import Tidal.Crossover.First
import Tidal.Selection.Family

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! The two orders of limits and the crossover refer to a single
set of positive increments for each typical base expansion. -/

structure PairLaw (p : Pair) : Prop where
  joint : Paired p.1 p.2
  half : Tendsto (fraction p.1 p.2) atTop (𝓝 (1/2))
  deleted : ∀ s t, Matching s t →
    Tendsto (fun n => matched mismatch p n (s n) (t n)/(s n).card) atTop (𝓝 (1/2))
  windows : ∀ k, Frequencies (record k) p
  erasure : Tendsto (fun n => Subsequence.share n p) atTop (𝓝 Subsequence.price)

theorem pair_law : ∀ᵐ p ∂area, PairLaw p := by
  have he := empirical error_test.int
  rw [error_test.centered] at he
  filter_upwards [product_matrix,paired_blocks,paired_cylinders,area_ac.ae_le he,matched_bits,
    matched_records,Subsequence.almost] with p ha hb hc hd hf hg hlcs
  refine ⟨⟨ha,hb,hc⟩,?_,hf,hg,hlcs⟩
  have hl := hd.add_const (1/2:ℝ)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_error,fraction,count]
  field_simp
  ring

variable {D : Set ℝ} {x : ℝ} {Y : ℝ → ℝ}

theorem full_neBot (h : RightFull D) : (𝓝[D] (0:ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,Metric.mem_closure_iff]
  intro r hr
  obtain ⟨t,ha,hb,hc⟩ := ((h.eventually_lt_const one_pos).and
    (((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin))).exists
  have hp : 0 < t := hc
  by_contra! hn
  have hs : Ioo 0 t ⊆ Dᶜ := fun a h' he => (hn a he).not_gt (by
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos h'.1]; exact h'.2.trans hb)
  rw [inter_eq_left.mpr hs,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hp.le,
    div_self hp.ne'] at ha
  exact ha.false

theorem Track.fixed (ht : Track x Y D) (n : ℕ) :
    ∀ᶠ ε in 𝓝[D] 0, fraction x (Y ε) n = 0 := by
  filter_upwards [ht.common,(depth_top x |>.mono_left (nhdsWithin_mono 0 ht.positive)).eventually
    (eventually_ge_atTop n)] with ε he hk
  rw [fraction,count_zero he.2 (Nat.le_succ_of_le hk),zero_div]

theorem Track.orders (ht : Track x Y D) (hl : ∀ ε ∈ D, PairLaw (x,Y ε)) :
    Tendsto (fun ε => limUnder atTop (fraction x (Y ε))) (𝓝[D] 0) (𝓝 (1/2)) ∧
    Tendsto (fun n => limUnder (𝓝[D] 0) (fun ε => fraction x (Y ε) n)) atTop (𝓝 0) := by
  have := full_neBot ht.full
  constructor
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hl _ hε).half.limUnder_eq
  apply tendsto_nhds_of_eventually_eq
  exact Eventually.of_forall fun n => (tendsto_nhds_of_eventually_eq (ht.fixed n)).limUnder_eq

theorem joint {C σ : ℝ} {u : Flux.Base} (hf : Selection.Family C σ u)
    {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict (Selection.selected C σ u), l ∈ Selection.selected C σ u ∧
      Diagonal (Selection.record u l) ∧ ∃ D, MeasurableSet D ∧
        Track (Selection.record u l) (fun ε => Selection.record u (l+ε)) D ∧
        ∀ ε ∈ D, l+ε ∈ Selection.selected C σ u ∧
          PairLaw (Selection.record u l,Selection.record u (l+ε)) ∧
          P (Selection.record u l,Selection.record u (l+ε)) := by
  filter_upwards [hf.fiber.pull diagonal_matrix,
    tracks hf.fiber (fun _ h _ h' => (hf.bilip h h').2) (pair_law.and hp)] with l hd he
  obtain ⟨hl,D,hm,hD,ht⟩ := he
  exact ⟨hl,hd,D,hm,ht,hD⟩

end
end Tidal.Crossover
