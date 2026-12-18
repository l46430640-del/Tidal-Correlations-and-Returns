import Tidal.Assembly.Decoder

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Crossover
open Alert (Window Rounded Value)
open Budget (joint Protocol probe)

namespace Online

variable {A C d B η ε x y K p c : ℝ} {R a w T : ℕ} {X Y : ℝ → ℂ}
  {price : ℝ → ℝ}

theorem announce (hm : price ε ≤ 2*m ε) (hp : 2*log (m ε) ≤ a)
    (ht : a+w ≤ Budget.joint x y)
    (hz : ∀ r s, Rounded A C d B η x (price ε) a r → Rounded A C d B η y (price ε) a s →
      Alert.confirmed (price ε) r s)
    (hv : ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ Echo.splitAt x y →
      ∃ K, Window A C d B η x y ε K a)
    (hx : ∀ a, Value A C d B η x a (Scan.phase X a))
    (hy : ∀ a, Value A C d B η y a (Scan.phase Y a))
    (hR : 1 < R) (round : Bool) (i k : ℕ → Scan.Cut) :
    Timely (run (predict R round price) R ε (price ε) X Y i k) w (gap x y,Echo.splitAt x y) := by
  let f := run (predict R round price) R ε (price ε) X Y i k
  have hs : f a ≠ none := by
    obtain ⟨_,_,hg,hn⟩ := hz _ _ (reading hp hR (hx a) round i) (reading hp hR (hy a) round k)
    unfold f run predict
    rw [if_pos hp,Alert.report_eq hg hn]
    simp
  obtain ⟨b,hb,hf⟩ := first_of_bound (P := fun b => f b ≠ none) (a := 0)
    (b := a) (fun _ h => (Nat.not_lt_zero _ h).elim) ⟨a,le_rfl,hs⟩
  have hu := hb.2
  refine ⟨b,le_trans (Nat.add_le_add_right hu _) ht,?_,fun j hj => not_not.mp (hf.2 j hj)⟩
  have hh : f b ≠ none := hf.1
  change f b = _
  unfold f run predict at hh ⊢
  split at hh
  next hcal =>
    rw [if_pos hcal]
    have h' : b ≤ Budget.joint x y := hu.trans ((Nat.le_add_right ..).trans ht)
    obtain ⟨_,hw⟩ := hv b hcal (h'.trans (min_le_right ..))
    exact sound hw hm h' (reading hcal hR (hx b) round i) (reading hcal hR (hy b) round k) hh
  exact (hh rfl).elim

theorem solve (h : Protocol A C d B η x y ε p c T)
    (he : p*log (m ε) = price ε)
    (ht : probe x (m ε) p c T+w ≤ Budget.joint x y)
    (hv : ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ Echo.splitAt x y →
      Window A C d B η x y ε K a)
    (hx : ∀ a, Value A C d B η x a (Scan.phase X a))
    (hy : ∀ a, Value A C d B η y a (Scan.phase Y a))
    (hR : 1 < R) (round : Bool) (i k : ℕ → Scan.Cut) :
    Timely (run (predict R round price) R ε (price ε) X Y i k) w (gap x y,Echo.splitAt x y) := by
  refine announce (he.symm.trans_le h.precision) (h.position le_rfl).1 ht ?_
    (fun a ha hn => ⟨K,hv a ha hn⟩) hx hy hR round i k
  intro r s hr hs
  have hz := h.last rfl he hr hs
  exact (show Alert.accepts (price ε) r s from ⟨_,_,hz⟩).confirmed

end Online

namespace Assembly

variable {δ d C σ ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {f : ℕ → ℕ → ℝ} {l : S} {w R : ℕ}

theorem Aligned.signals (h : N.Aligned f) (he : ε ∈ N.changes l)
    (c : ℝ) (r : Rider (Data.first d)) (t : Rider (Data.second d))
    (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) :
    let X := ((N.model c l).world ε).g
    (∀ a, Value (u 0) C (Data.margin d) 0 1 (Selection.record u l) a (Scan.phase (f.signal X) a)) ∧
    (∀ a, Value (u 0) C (Data.margin d) 0 1 (Selection.record u (N.rate l ε)) a
      (Scan.phase (g.signal X) a)) := by
  intro X
  have p := h.pairing c l r t
  have hp (a) := (p.bit_images 1 0 (.inr he) a f g).values (.inr he)
  constructor
  · intro a
    rw [Scan.phase,(p.here_all ε f).stamps,Logbook.stamp]
    exact (hp a).1
  intro a
  rw [Scan.phase,(p.there_all ε (.inr he) g).stamps,Logbook.stamp]
  exact (hp a).2

/-- The same online rule works at every base. On the entire range of
admissible precisions it needs neither the earlier index nor an
external signal to stop. -/
theorem Aligned.solve (h : N.Aligned f) (l : S) (hR : 1 < R) :
    ∀ᶠ ε in 𝓝[N.changes l] 0, ∀ (w : ℕ) (price : ℝ → ℝ),
      N.Splits l ε → N.Advance l 0 1 ε (price ε) 1 w →
      ∀ round, N.Success (Online.predict R round price) R w l ε (price ε) := by
  obtain ⟨_,_,hh⟩ := (N.forecast l 0 one_pos).window
  filter_upwards [self_mem_nhdsWithin,hh] with ε hε hv w price hs ha round
  obtain ⟨_,he,T,ht,hw,_⟩ := ha
  refine ⟨hε,hs,?_⟩
  intro c r t q g i k X
  have hs' := h.signals hε c r t q g
  exact Online.solve ht he hw hv hs'.1 hs'.2 hR round i k

end Assembly
end
end Tidal.Letter
