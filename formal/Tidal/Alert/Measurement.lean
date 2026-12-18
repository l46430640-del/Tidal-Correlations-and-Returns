import Tidal.Alert.Sample

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

variable {α : Type} {f : Bool × ℕ → α} {x y A B C d η b : ℝ}

def decoded (f : Bool × ℕ → α) (σ : ℝ → ℂ) (c : ℕ → Scan.Cut) (i : ℕ) :=
  f (Scan.word σ c i,Scan.lengths σ c i)

/-- All phase estimates can be made independently on each side. The
comparison is with the real records, including their proper time cuts. -/
def Predict (f : Bool × ℕ → α) (A C d B η b K x y m : ℝ) (L n : ℕ) :=
  ∀ (g : Weaver.Metric) (e : Logbook A C x) (s : Logbook A C y),
  Site d g e → Site d g s →
  ∀ p q, Series η B b g e L p → Series η B b g s L q →
  ∃ a, Report f x m b K L n a p q ∧
    |2*log (e.continuants a).1-log |p a-q a|-m| ≤ K ∧
    ∀ j, Found f (p a) (q a) (exp (-power b a)) j →
      ∀ (u : Axes e) (v : Axes s), Readings g u → Readings g v →
        ∀ c h, First (fun i => decoded f (u.signal g) c i ≠ decoded f (v.signal g) h i) (a+j)

variable {ι : Type} {l : Filter ι} {X Y m : ι → ℝ} {n k : ι → ℕ} {S : Set ℝ}

theorem Comparison.measure (c : Comparison l S f X Y m n k)
    (A C B : ℝ) (hd : 0 < d) (hη : 0 < η) (hb : 0 < b) (hh : b < h) :
    ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ i in l,
      Predict f A C d B η b K (X i) (Y i) (m i) L (n i) := by
  obtain ⟨K,hK,hb'⟩ := c.stop hb
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (calibration A C B hd hη hb hh c.regular)
  have hk := c.extent.pos_mul_atTop (one_div_pos.mpr hpos) c.late
  have hn : ∀ᶠ i in l, 0 < k i := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0), c.late.eventually (eventually_gt_atTop 0)]
      with i hu hv
    rwa [div_mul_cancel₀ _ hv.ne',Nat.cast_pos] at hu
  obtain ⟨_,_,hr⟩ := c.rate
  refine ⟨K,hK,J,fun L hL => ?_⟩
  filter_upwards [hb' K le_rfl L,hn,hr,c.sites] with i hi hn hr hs g e s he ht p q hp hq
  obtain ⟨a,ha⟩ := hi p q fun a ha =>
    ⟨hJ _ (hL.trans ha.1) hs.1 he _ le_rfl _ (hp _ ha.1),hJ _ (hL.trans ha.1) hs.2 ht _ le_rfl _ (hq _ ha.1)⟩
  refine ⟨a,ha,?_,fun j hj u v hu hv c h => ?_⟩
  · rw [e.Q_eq (c.regular.point _ hs.1)]
    exact ha.contrast
  dsimp only [decoded]
  rw [hu.bits,hv.bits,hu.digits,hv.digits,e.word_eq,s.word_eq,e.digits,s.digits,ha.correct _ hj]
  exact (hr 0 hn).different

end
end Tidal.Alert
