import Tidal.Pattern.Spelling

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

variable {D H : Set ℝ} {L : ℝ → ℕ}
  {u : ℕ → Bool} {r : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}

theorem Freedom.bands (h : Freedom D u r V T) (hd : RightFull H)
    (hL : Tendsto L (𝓝[>] 0) atTop) :
    ∃ z : ℕ → ℝ, (∀ k, 0 < z k) ∧ StrictAnti z ∧ Tendsto z atTop (𝓝 0) ∧
      (∀ k ε, ε ∈ Ioo 0 (z k) → k+1 ≤ L ε) ∧
      ∀ k, Band (D ∩ H) u r V T (k+1) (z (k+1)) (z k) := by
  choose d hd' hc using fun k : ℕ => mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hL.eventually (eventually_ge_atTop (k+1)))
  let a (k : ℕ) := min (d k) (1/((k:ℝ)+1))
  have ha (k) : 0 < a k := lt_min (hd' k) (by positivity)
  let E := fun k => Ioc 0 (a k)
  have step (k : ℕ) (x : E k) :
      ∃ y : E (k+1), (y:ℝ) < x ∧ Band (D ∩ H) u r V T (k+1) y x := by
    obtain ⟨η,hη,hl,n,hn,hu,hv⟩ := h.band hd x.property.1 (Nat.succ_pos k)
    refine ⟨⟨_,lt_min hη (ha (k+1)),min_le_right ..⟩,(min_le_left ..).trans_lt hl,
      n,hn,hu,fun w => ?_⟩
    obtain ⟨ε,hε,he,hs⟩ := hv w
    exact ⟨ε,hε,⟨(min_le_left ..).trans_lt he.1,he.2⟩,hs⟩
  choose f hf using step
  let Z : ∀ k, E k := Nat.rec (motive := fun k => E k) ⟨a 0,ha 0,le_rfl⟩ f
  refine ⟨fun k => (Z k).val,fun k => (Z k).property.1,strictAnti_nat_of_succ_lt
    (fun k => (hf k (Z k)).1),?_,?_,fun k => (hf k (Z k)).2⟩
  · exact squeeze_zero (fun k => (Z k).property.1.le)
      (fun k => (Z k).property.2.trans (min_le_right ..)) tendsto_one_div_add_atTop_nhds_zero_nat
  exact fun k ε hε => hc k ⟨hε.1,hε.2.trans_le ((Z k).property.2.trans (min_le_left ..))⟩

/-- A single monotone choice of growing widths can exhibit every possible
binary word at the first length split, even subject to a prescribed cap. -/
structure Staircase (D : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ) (V : ℝ → ℕ → Bool)
    (T : ℝ → ℕ → ℕ) (L b : ℝ → ℕ) : Prop where
  anti : AntitoneOn b (Ioi 0)
  grows : Tendsto b (𝓝[>] 0) atTop
  cap : ∀ᶠ ε in 𝓝[>] (0:ℝ), b ε ≤ L ε
  words : ∀ k : ℕ, 0 < k → ∃ n ≥ k, (∀ j < k, u (n+j) = true) ∧
    ∀ w : Fin k → Bool, ∃ ε ∈ D, 0 < ε ∧ b ε = k ∧ Spelling u (V ε) r (T ε) n w
  small : ∀ δ > 0, ∀ᶠ k in atTop, ∀ ε, 0 < ε → b ε = k → ε < δ

theorem Freedom.staircase (h : Freedom D u r V T) (hd : RightFull H)
    (hL : Tendsto L (𝓝[>] 0) atTop) :
    ∃ b, Staircase (D ∩ H) u r V T L b := by
  obtain ⟨z,hp,ha,ht,hc,hw⟩ := h.bands hd hL
  let b (ε : ℝ) := sInf {k | z k ≤ ε}
  have start {ε : ℝ} (hε : 0 < ε) : z (b ε) ≤ ε :=
    Nat.sInf_mem (ht.eventually_le_const hε).exists
  have below {ε : ℝ} {k : ℕ} (he : z k ≤ ε) : b ε ≤ k :=
    Nat.sInf_le (show k ∈ {j | z j ≤ ε} from he)
  have above {ε : ℝ} {k : ℕ} (hε : 0 < ε) (he : ε < z k) : k < b ε :=
    lt_of_not_ge fun hg => he.not_ge ((ha.antitone hg).trans (start hε))
  refine ⟨b,fun ε hε t _ he => below ((start hε).trans he),tendsto_atTop.mpr ?_,?_,?_,?_⟩
  · intro k
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (hp k)).filter_mono nhdsWithin_le_nhds] with ε hε he
    exact (above hε he).le
  · filter_upwards [self_mem_nhdsWithin] with ε he
    rcases hε : b ε with _|k
    · exact Nat.zero_le _
    exact hc k ε ⟨he,lt_of_not_ge fun hj => (below hj).not_gt (by omega)⟩
  · rintro (_|k) hk
    · omega
    obtain ⟨n,hn,hu,hv⟩ := hw k
    refine ⟨n,hn,hu,fun w => ?_⟩
    obtain ⟨ε,hε,he,hs⟩ := hv w
    have he' := (hp _).trans he.1
    exact ⟨ε,hε,he',le_antisymm (below he.1.le) (above he' he.2),hs⟩
  intro δ hδ
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hδ).exists
  filter_upwards [eventually_gt_atTop k] with j hj ε he hε
  exact (lt_of_not_ge fun hj' => (below hj').not_gt (hε.symm ▸ hj)).trans hk

end
end Tidal.Pattern
