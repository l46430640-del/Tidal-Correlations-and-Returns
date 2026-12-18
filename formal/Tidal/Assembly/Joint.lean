import Tidal.Assembly.Cost
import Tidal.Assembly.Targets
import Tidal.Assembly.Refined
import Tidal.Assembly.Prompt

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Deadline (Clear)
open Spelling (peak peak_pos)

variable {δ d C σ ε M b c ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L : ℕ}

/-- Matched ones after the first unequal digit. A bounded digit pair there
saves one charge, regardless of the length of the intervening word. -/
def linkedOnes (N : Assembly δ d C σ u S) (l : S) (ε : ℝ) :=
  Spelling.between (Selection.record u l) (Selection.record u (N.rate l ε))

theorem Precision.matched (h : N.Precision) (l : S) {r : ℝ}
    (hr : r ∈ Ioc (0:ℝ) (1/100000)) (hk : 0 < k) :
    volume (Ioo 0 r ∩ {ε | ε ∈ N.changes l ∧ k ≤ N.linkedOnes l ε}) ≤
      ENNReal.ofReal (6/5*peak k*r) := by
  refine (measure_mono ?_).trans
    (Spelling.between_bound h.chart h.fine l.2 hr hk)
  rintro ε ⟨hi,he,hk⟩
  refine ⟨hi,?_,?_⟩
  · rw [← N.rate_mem he]
    exact (N.rate l ε).2
  rw [← N.rate_mem he]
  exact hk

theorem Aligned.jointly (h : N.Aligned v) (he : ε ∈ N.changes l) (hs : N.Splits l ε)
    {price : ℝ → ℝ} (hR : 1 < R) (round : Bool)
    (hv : Clear (u 0) C (Data.margin d) 0 1 (Selection.record u l)
      (Selection.record u (N.rate l ε)) ε (price ε) (Deadline.extraFee L) w (w+k))
    (hl : (N.positions l ε).1 ≤ (N.positions l ε).2 + L) (hk : N.linkedOnes l ε < k+1) :
    N.Success (Online.predict R round price) R w l ε (price ε) := by
  refine ⟨he,hs,?_⟩
  intro c r t f g i j
  obtain ⟨hx,hy⟩ := h.signals he c r t f g
  have ha := Nat.sub_add_cancel hv.space
  refine Online.announce hv.precision (hv.start le_rfl) ha.le ?_ hv.window hx hy hR round i j
  intro p q hp hq
  by_contra hnone
  have hh := hv.report ha hl hk hp hq
  rw [Alert.report,if_neg hnone] at hh
  cases hh

/-- First answer at the prescribed lead, on all realizations. -/
def Prompt (N : Assembly δ d C σ u S) (P : Strategy) (R w : ℕ) (l : S) (ε Z : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    ∀ c (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i k,
      let X := ((N.model c l).world ε).g
      let q := N.positions l ε
      let a := min q.1 q.2-w
      let f := Online.run P R ε Z (f.signal X) (g.signal X) i k
      a+w = min q.1 q.2 ∧ f a = some q ∧ ∀ b < a, f b = none

theorem Prompt.success {P : Strategy} (h : N.Prompt P R w l ε M) :
    N.Success P R w l ε M := by
  refine ⟨h.1,h.2.1,?_⟩
  intro c r t f g i j
  obtain ⟨ha,hh⟩ := h.2.2 c r t f g i j
  exact ⟨_,ha.le,hh⟩

theorem Aligned.prompt (h : N.Aligned v) (he : ε ∈ N.changes l) (hs : N.Splits l ε)
    {price : ℝ → ℝ} (hR : 1 < R) (round : Bool)
    (hv : Clear (u 0) C (Data.margin d) 0 1 (Selection.record u l)
      (Selection.record u (N.rate l ε)) ε (price ε) (Deadline.extraFee L) w (w+k))
    (hl : (N.positions l ε).1 ≤ (N.positions l ε).2 + L) (hk : N.linkedOnes l ε < k+1) :
    N.Prompt (Online.prompt R w round price) R w l ε (price ε) ∧
      N.Success (Online.predict R round price) R w l ε (price ε) := by
  refine ⟨⟨he,hs,?_⟩,h.jointly he hs hR round hv hl hk⟩
  intro c r t f g i j
  obtain ⟨hx,hy⟩ := h.signals he c r t f g
  exact Online.on_time hv hl hk hx hy hR round i j

/-- At cost c>2(w+k), the same bound applies to the union over all
radices, either rounding convention, and all launches. -/
def Joint (N : Assembly δ d C σ u S) :=
  ∀ w k : ℕ, 0 < k → ∀ c : ℝ, 2*((w:ℝ)+k) < c → ∀ b : ℝ,
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > 6/5*peak k,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | ∀ R : ℕ, 1 < R → ∀ round,
          N.Prompt (Online.prompt R w round (budget c b)) R w ⟨l,hl⟩ ε (budget c b ε) ∧
          N.Success (Online.predict R round (budget c b)) R w ⟨l,hl⟩ ε (budget c b ε)}ᶜ)
            ≤ ENNReal.ofReal (α*r)

/-- The same exceptional-set estimate applies to any decision made
from the protected round, with either clock for the precision. -/
theorem Lag.guide (hg : N.Lag)
    (ht : N.Prepares) {B η z : ℝ} (hη : 0 < η) (T : S → ℝ → ℕ)
    (hz : 0 ≤ z) (hc : ∀ a r, r ∈ Ioc (0:ℝ) (1/100000) →
      volume (Ioo 0 r ∩ {ε | ε ∈ N.changes a ∧ k+1 ≤ T a ε}) ≤ ENNReal.ofReal (z*r))
    (hcost : 2*((w:ℝ)+(k+1:ℕ)) < c) (lo : ℝ) (P : S → ℝ → Prop)
    (step : ∀ l L, ∀ᶠ ε in 𝓝[N.changes l] 0,
      ε ∈ N.changes l → N.Splits l ε →
      Clear (u 0) C (Data.margin d) B η (Selection.record u l)
        (Selection.record u (N.rate l ε)) ε (budget c lo ε) (Deadline.extraFee L) w (w+k) →
      (N.positions l ε).1 ≤ (N.positions l ε).2+L →
      T l ε < k+1 → P l ε) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > z,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩ {ε | P ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (α*r) := by
  filter_upwards [ht] with l hl
  obtain ⟨hl,hh⟩ := hl
  let a : S := ⟨l,hl⟩
  let p := c-2*((w+k:ℕ):ℝ)
  have hp : 2 < p := by unfold p; push_cast at hcost ⊢; linarith only [hcost]
  obtain ⟨U,hU,_,hu,hv⟩ := hh p hp
  refine ⟨hl,fun α hα => ?_⟩
  rw [show α = z+(α-z) by ring]
  refine hg.allow hU hu hz (hc a) ?_ (sub_pos.mpr hα)
  intro L
  have h' := hv w (w+k) (Deadline.extraFee L) (Deadline.extraFee_pos L) lo B η hη
  rw [show 2*((w+k:ℕ):ℝ)+p = c by unfold p; ring] at h'
  filter_upwards [self_mem_nhdsWithin,h',(step a L).filter_mono (nhdsWithin_mono _ hU)]
    with ε he ht hs hl hh
  have hc := hU he
  exact hs hc ht.1 ht.2 hl (lt_of_not_ge fun hk => hh ⟨hc,hk⟩)

theorem Aligned.joint (h : N.Aligned v)
    (ht : N.Prepares) (hc : N.Precision) (hg : N.Lag) : N.Joint := by
  intro w k hk c hcost b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine hg.guide ht (B := 0) one_pos N.linkedOnes
    (by have := peak_pos (k+1); positivity : 0 ≤ 6/5*peak (k+1))
    (fun a _ hr => hc.matched a hr (Nat.succ_pos k)) hcost b
    (fun l ε => ∀ R : ℕ, 1 < R → ∀ round,
          N.Prompt (Online.prompt R w round (budget c b)) R w l ε (budget c b ε) ∧
          N.Success (Online.predict R round (budget c b)) R w l ε (budget c b ε)) ?_
  intro a L
  filter_upwards with ε he hs hv hl hk
  exact fun R hR round => h.prompt he hs hR round hv hl hk

theorem Joint.feasible (hj : N.Joint) (hR : 1 < R) (hk : 0 < k) (hr : 6/5*peak k ≤ ρ)
    (hc : 2*((w:ℝ)+k) < c) : c ∈ N.feasible R w ρ := by
  refine ⟨0,Online.prompt R w false (budget c 0),?_⟩
  filter_upwards [hj w k hk c hc 0] with l hl
  obtain ⟨he,hp⟩ := hl
  refine ⟨he,fun α hα => ?_⟩
  filter_upwards [hp α (hr.trans_lt hα)] with r hb
  refine (measure_mono ?_).trans hb
  exact fun _ h => ⟨h.1,fun h' => h.2 (h' R hR false).1.success⟩

end
end Tidal.Letter.Assembly
