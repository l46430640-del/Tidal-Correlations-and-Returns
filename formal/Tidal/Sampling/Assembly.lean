import Tidal.Sampling.Tags
import Tidal.Scan.Finite
import Tidal.Percentile.Assembly
import Tidal.Percentile.Stopping

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory
open scoped Classical ENNReal

namespace Assembly
open Timing

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

def Samples (N : Assembly δ d C σ u S) := ∀ l, ∀ ε ∈ N.changes l,
  Sampling.Ordinary (Selection.record u l,phases u l (N.changes l) ε)

/-- Both instruments can change the cut at every mark. The last
window ends with a passage count at mark n+k. -/
def Estimate (N : Assembly δ d C σ u S) (l : S) (ε : ℝ) (n k : ℕ) (v r : ℝ) :=
  ∀ c, ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    ∀ (f : Axes (N.west l x)) (a : Axes (N.series l y ε)) (i j : ℕ → Scan.Cut),
      let g := ((N.model c l).world ε).g
      ∀ (t s : ℝ) (X Y : ℝ → ℂ),
        EqOn X (f.signal g) (Ico 0 t) → EqOn Y (a.signal g) (Ico 0 s) →
        (∀ m < n+k, (N.west l x).beat m < t ∧ (N.series l y ε).beat m < s) →
        Sampling.Reliable n k v r (Scan.lengths X i) (Scan.lengths Y j)

theorem Aligned.estimate (h : N.Aligned w) {l : S} {n k : ℕ} {ε v r : ℝ}
    (he : ε = 0 ∨ ε ∈ N.changes l)
    (hl : 1 ≤ log n)
    (hr : |Sampling.read (Selection.record u l) (phases u l (N.changes l) ε) n (Sampling.trim n k) -
      Sampling.curve n k v| < r) :
    N.Estimate l ε n k v r := by
  intro c x y f a i j
  dsimp only
  intro t s X Y hX hY hm
  have hp := h.pairing c l x y
  have hx := hp.here_all ε f
  have hy := hp.there_all ε he a
  have ht := (N.model c l).selection.law
  have hz : Point (phases u l (N.changes l) ε) := by
    rcases he with he|he
    · rw [he,ht.zero]
      exact ht.base.typical.1
    exact (ht.perturbed _ he).right.base.typical.1
  apply Sampling.reliable hl
  have ht' : n+Sampling.trim n k ≤ n+k := Nat.add_le_add_left (min_le_left ..) _
  have he := Sampling.local_measurement (N := n) (k := Sampling.trim n k)
    (fun m hn => hx.retained_length hX i (hm _ (hn.trans_le ht')).1)
    (fun m hn => hy.retained_length hY j (hm _ (hn.trans_le ht')).2)
  rw [he,Logbook.digits,Logbook.digits,
    Sampling.measured_eq ht.base.typical.1 hz]
  exact hr

/-- Count the late marks directly in the two records before their
respective stops. Arbitrary continuations after these stops are allowed. -/
def AtStop (N : Assembly δ d C σ u S) (l : S)
    (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (τ L : ℝ) (o : Instrument) (ε : ℝ) (K : ℕ) (w r : ℝ) :=
  ∀ c, ∀ (f : Axes (N.west l x)) (a : Axes (N.series l y ε)) (i j : ℕ → Scan.Cut),
    let g := ((N.model c l).world ε).g
    let t := f.stop g τ L o
    let s := a.stop g τ L o
    ∀ X Y : ℝ → ℂ, EqOn X (f.signal g) (Ico 0 t) → EqOn Y (a.signal g) (Ico 0 s) →
    ∀ n ≥ K, ∀ k ≥ K, n+k = min (Scan.recorded X t) (Scan.recorded Y s) →
      Sampling.Reliable n k w r (Scan.lengths X i) (Scan.lengths Y j)

theorem Aligned.at_stop (h : N.Aligned w) {l : S} {ε τ L v r : ℝ} {K : ℕ}
    {x : Rider (Data.first d)} {y : Rider (Data.second d)} {o : Instrument}
    (hε : ε ∈ N.changes l) (hτ : 0 < τ) (hL : 0 < L)
    (he : ∀ n ≥ K, ∀ k ≥ K, n+k = paired (N.west l x) (N.series l y ε) τ L o →
      N.Estimate l ε n k v r) : N.AtStop l x y τ L o ε K v r := by
  intro c f a i j
  dsimp only
  intro X Y hX hY n hn k hk hnk
  have hp := h.pairing c l x y
  have hx := hp.here_all ε f
  have hy := hp.there_all ε (.inr hε) a
  rw [hx.recorded hτ hL o hX,hy.recorded hτ hL o hY] at hnk
  refine he n hn k hk hnk c x y f a i j _ _ X Y hX hY fun m hm => ?_
  rw [hnk,lt_min_iff] at hm
  exact ⟨(hx.completed hτ hL o).mp hm.1,(hy.completed hτ hL o).mp hm.2⟩

structure Information (N : Assembly δ d C σ u S) : Prop where
  fixed : ∀ l, ∀ ε ∈ N.changes l, ∀ r > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K,
    N.Estimate l 0 n k 0 r ∧ N.Estimate l ε n k 1 r
  varying : ∀ l, ∀ r > 0, ∃ K : ℕ, ∀ᶠ ε in 𝓝[N.changes l] 0,
    ∀ n ≥ K, ∀ k ≥ K, N.Estimate l ε n k (Percentile.weight ε n) r
  cutoff : ∀ l (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    ∀ τ > 0, ∀ o : Instrument, ∀ ρ > 0, ∀ r > 0, ∃ K : ℕ,
      ∀ᶠ L in allowed ρ (N.changes l),
        N.AtStop l x y τ L o (amplitude ρ L) K (1-min ρ 1) r

theorem Aligned.information (h : N.Aligned w) (hs : N.Samples) : N.Information := by
  have aux (l : S) : ∃ z, Sampling.Ordinary (Selection.record u l,z) := by
    obtain ⟨_,hε,_⟩ := (N.model 0 l).selection.law.exists
    exact ⟨_,hs l _ hε⟩
  constructor
  · intro l ε hε r hr
    obtain ⟨K,hK⟩ := Sampling.separated (hs l ε hε) hr
    obtain ⟨B,hB⟩ := Sampling.large K
    refine ⟨B,fun n hn k hk => ?_⟩
    obtain ⟨hl,hN,_,hj⟩ := hB n hn k hk
    obtain ⟨h₁,h₂⟩ := hK n hN _ hj
    refine ⟨h.estimate (.inl rfl) hl ?_,h.estimate (.inr hε) hl ?_⟩
    · rw [(N.model 0 l).selection.law.zero,Sampling.curve,zero_mul,sub_zero]
      exact h₁
    rwa [Sampling.curve,Sampling.same_contrast hl,← Sampling.curve] at h₂
  · intro l r hr
    obtain ⟨z,hz⟩ := aux l
    obtain ⟨K,hK⟩ := Sampling.transition (N.model 0 l).selection.law.toShared.toTrack hz hr
    obtain ⟨B,hB⟩ := Sampling.large K
    refine ⟨B,?_⟩
    filter_upwards [hK,self_mem_nhdsWithin] with ε he hε n hn k hk
    obtain ⟨hl,hN,_,hj⟩ := hB n hn k hk
    apply h.estimate (.inr hε) hl
    have hv := he n hN _ hj
    rw [Sampling.curve,Sampling.same_contrast hl,← Sampling.curve] at hv
    exact hv
  intro l x y τ hτ o ρ hρ r hr
  obtain ⟨z,hz⟩ := aux l
  obtain ⟨_,hx,hy,_⟩ := (h.pairing 0 l x y).quantitative.cutoff τ hτ o ρ hρ
  obtain ⟨_,hw⟩ := Percentile.stopping hx hy
  obtain ⟨K,hK⟩ := Sampling.stopping (N.model 0 l).selection.law.toShared.toTrack hz
    (move hρ) hw hr
  obtain ⟨B,hB⟩ := Sampling.large K
  refine ⟨B,?_⟩
  filter_upwards [hK,(move hρ).eventually (self_mem_nhdsWithin (s := N.changes l)),
    (eventually_gt_atTop (0:ℝ)).filter_mono inf_le_left] with L hL hl hp
  apply h.at_stop hl hτ hp
  intro n hn k hk hnk
  obtain ⟨ht,hN,hk',hj⟩ := hB n hn k hk
  exact h.estimate (.inr hl) ht (hL n hN k hk' hnk _ hj (Sampling.same_contrast ht _))

/-- For any fixed admitted positive step this order of magnitude
cannot be improved, even for one fixed pair of launches and triads. -/
theorem Information.sharp (h : N.Information) {l : S} {ε : ℝ} (hε : ε ∈ N.changes l)
    (x : Rider (Data.first d)) (y : Rider (Data.second d)) (c : ℝ)
    (f : Axes (N.west l x)) (a : Axes (N.series l y ε))
    (i j : ℕ → Scan.Cut) (b : ℕ → ℕ) :
    let g := ((N.model c l).world ε).g
    Sampling.Consistent b (Scan.lengths (f.signal g) i) (Scan.lengths (a.signal g) j) ↔
      Sampling.Sparse b := by
  apply Sampling.sharp
  intro r hr
  obtain ⟨K,hK⟩ := h.fixed l ε hε r hr
  refine ⟨K,fun n hn k hk => (hK n hn k hk).2 c x y f a i j
    (N.west l x).endTime (N.series l y ε).endTime _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    fun m _ => ⟨((N.west l x).beat_in m).2,((N.series l y ε).beat_in m).2⟩⟩

end Assembly

end
end Tidal.Letter
