import Tidal.Assembly.Independent
import Tidal.Balance.Transfer

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster (budget)
open Bell (price roundAt)
open Balance (allowance bad threshold)

variable {δ d C σ c b B η α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w k J : ℕ}

private theorem reserve {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z ≥ (0:ℝ), ∀ M Z : ℝ, M+z ≤ Z → 4*exp (-Z) ≤ ρ*exp (-M) := by
  refine ⟨max 0 (log (4/ρ)),le_max_left ..,fun M Z h => ?_⟩
  have hh : 4/ρ ≤ exp (Z-M) := (log_le_iff_le_exp (by positivity)).mp
    (by linarith [le_max_right (0:ℝ) (log (4/ρ))])
  rw [sub_eq_add_neg,exp_add] at hh
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [(div_le_iff₀ hρ).mp hh]

/-- A single deterministic rule at each precision, independent of
the tolerated loss and of all the auxiliary exceptional sets. -/
def Optimal (N : Assembly δ d C σ u S) :=
  ∀ B, ∀ η > 0, ∃ J, ∀ w k : ℕ, 0 < k → ∀ c : ℝ, 2*((w:ℝ)+k) < c → ∀ b : ℝ,
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > Warning.error k,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | N.Strikes B η w (Balance.rule k w J (price c b)) (price c b) ⟨l,hl⟩ ε}ᶜ)
          ≤ ENNReal.ofReal (α*r)

theorem Lag.optimal (hg : N.Lag) (hd : 0 < Data.margin d)
    (ht : N.Prepares) (hc : N.Precision) (hm : MeasurableSet S) : N.Optimal := by
  intro B η hη
  obtain ⟨J,hJ⟩ := Bell.reliable (u 0) C hd hη B
  refine ⟨J,fun w k hk c hcost b => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  filter_upwards [ht,ae_all_iff.mpr (fun n : ℕ =>
    hc.chart.similar hm (show 0 < 1/(n+1:ℝ) by positivity))] with l hl hsim
  obtain ⟨hl,hh⟩ := hl
  let a : S := ⟨l,hl⟩
  let p := c-2*((w+k:ℕ):ℝ)
  have hp : 2 < p := by unfold p; push_cast at hcost ⊢; linarith only [hcost]
  obtain ⟨U,hU,_,hu,hv⟩ := hh p hp
  refine ⟨hl,fun α hα => ?_⟩
  obtain ⟨n,hn⟩ := Balance.allowance_small hα
  let t := 1/(n+1:ℝ)
  let q := allowance (k+1) t
  have hq : q < α := hn
  have ht : 0 < t := by unfold t; positivity
  have hq' : 0 ≤ q := by unfold q allowance; have := Balance.price_pos hk; positivity
  obtain ⟨D,hD,F,hF,hf⟩ := hsim n
  let V := U ∩ F
  have hV : V ⊆ N.changes a := inter_subset_left.trans hU
  have hadd (ε) (he : ε ∈ V) : l+ε ∈ S := by
    change a.val+ε ∈ S
    rw [← N.rate_mem (hV he)]
    exact (N.rate a ε).2
  rw [show α = q+(α-q) by ring]
  refine hg.allowFor hV (Streak.full_inter hu hF) hq' ?_ (sub_pos.mpr hq)
  intro L
  obtain ⟨R,hR,ρ,hρ,hrobust⟩ := Balance.robust L ht
  let Q := {ε | ε ∈ V ∧ bad (k+1) t (threshold w) R
    (Selection.record u l) (Selection.record u (l+ε))}
  refine ⟨Q,fun r hr => Balance.spatial hc.chart hl hD (hf.subset inter_subset_right)
    hadd hr.1 hk ht hR,?_⟩
  obtain ⟨z,hz,hz'⟩ := reserve hρ
  let lo := b+2*log (1/Entropy.h)-1-z
  have h' := hv w (w+k) (Deadline.extraFee L) (Deadline.extraFee_pos L) lo B η hη
  rw [show 2*((w+k:ℕ):ℝ)+p = c by unfold p; ring] at h'
  have ha := (Bell.later (N.model 0 a) w).mono_left (nhdsWithin_mono 0 hV)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Balance.enough_late ht (k+1) w)
  have hdif := (Bell.difference (N.model 0 a) w c b).mono_left (nhdsWithin_mono 0 hV)
  filter_upwards [self_mem_nhdsWithin,h'.filter_mono (nhdsWithin_mono _ inter_subset_left),
    ha.eventually (eventually_ge_atTop m),ha.eventually (eventually_ge_atTop (max J L)),
    ha.eventually (Bell.price_le c b),hdif.eventually (Ioi_mem_nhds (sub_one_lt _))]
    with ε he hu hlarge hi hle hdiff hlag hout
  let i := roundAt u a (N.changes a) w ε
  have hprice : budget c lo ε + z ≤ Bell.scale i (price c b i) := by
    rw [Bell.scale,min_eq_left hle]
    simp only [lo,budget] at hdiff ⊢
    linarith only [hdiff]
  refine ⟨hV he,hu.1,Balance.rings hu.2 hlag ?_ hJ hi
    ((le_add_of_nonneg_right hz).trans hprice) (hz' _ _ hprice)⟩
  intro hv
  have hbig := hm (Echo.splitAt (Selection.record u a) (Selection.record u (N.rate a ε)))
    (hlarge.trans ((Nat.sub_le ..).trans (min_le_right ..)))
  have hnot : ¬bad (k+1) t (threshold w) R (Selection.record u a)
      (Selection.record u (N.rate a ε)) := by
    rw [N.rate_mem (hV he)]
    exact fun hx => hout ⟨he,hx⟩
  exact ⟨fun hd => hnot ⟨hv,.inl ⟨hbig,hd⟩⟩,hrobust _ (fun hr => hnot ⟨hv,.inr hr⟩)⟩

theorem Aligned.attain (h : N.Aligned v) (hu : N.Optimal)
    (hR : 1 < R) (hk : 0 < k) (hr : Warning.error k ≤ α) (hc : 2*((w:ℝ)+k) < c) :
    c ∈ N.independent R w α := by
  obtain ⟨J,hJ⟩ := hu 0 1 one_pos
  exact h.use_current hR hr (hJ w k hk c hc 0)

end
end Tidal.Letter.Assembly
