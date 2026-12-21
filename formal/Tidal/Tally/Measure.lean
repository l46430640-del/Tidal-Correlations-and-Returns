import Tidal.Tally.Segments

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

variable {A B f : ℝ → ℝ} {P M₁ Q M₂ : ℝ → ℕ}

theorem congr (h : Trim.Result A P M₁) (he : ∀ᶠ L in atTop, P L = Q L ∧ M₁ L = M₂ L) :
    Trim.Result A Q M₂ := by
  refine ⟨h.limit.congr' ?_,fun c hc => ?_,fun c hc => ?_,fun c => ?_⟩
  · filter_upwards [he] with L h using by rw [h.1,h.2]
  · filter_upwards [he,h.lower c hc] with L h hx using by rwa [← h.1]
  · exact (h.near c hc).mp (he.mono fun L h hx => by rwa [← h.1])
  exact (h.high c).mp (he.mono fun L h hx => by rwa [← h.1])

variable (p : Cutoff.Track a γ C δ) (e : Chain a x J C) (r : Record a J γ w)
include p e r

theorem all (u : Stream J) (hu : Tendsto u.era atTop atTop)
    (h₀ : u.missed = w.initial) (Y : ℝ) (Q : ℝ → Prop)
    (h₁ : ∀ i, Q (w.hit i) ↔ u.passage i < Y)
    (h₂ : ∀ k, Q (w.bit k) ↔ u.era k < Y) :
    passages a γ Q = u.total Y ∧ endings a γ Q = u.observed Y ∧
      longest γ w Q = Trim.removed x u Y := by
  have hp : passages a γ Q = u.total Y := by
    rw [Stream.total,h₀]
    exact Cutoff.enumeration (f := w.hit) (fun _ ht => r.all_pass (p.launch.le.trans ht))
      (r.chronology e p.full).1 w.begin (fun i => (h₁ i).trans
        (index_iff u.pulses (u.passage_top hu)).symm)
  have he : endings a γ Q = u.observed Y := by
    rw [← Nat.sub_zero (u.observed Y)]
    refine Cutoff.enumeration (f := w.bit) (fun _ ht => ?_)
      (r.chronology e p.full).2.1 w.start
      (fun i => (h₂ i).trans (index_iff u.bits hu).symm)
    simp only [r.all_bits (p.launch.le.trans ht),Nat.zero_le,true_and]
  refine ⟨hp,he,?_⟩
  rw [longest,Trim.removed,Trim.head,head p e r,h₀,funext (digit p e r),hp,he]
  rfl

variable (g : Generic.Standard x)
include g

theorem measured (hf : MonotoneOn f (Ici a.o.a)) (hk : 0 < K) (c : ℝ)
    (hy : ∀ t ≥ a.o.a, Duration.Range K (a.o.T t) (f t))
    (ha : Tendsto A atTop atTop) (hb : Tendsto B atTop atTop)
    (hi : ∀ᶠ s in atTop, A (B s) = s)
    {Q : ℝ → ℝ → Prop}
    (hQ : ∀ᶠ L in atTop, ∀ t ≥ a.o.a, Q L t ↔ dial c (f t) < A L) :
    Law x γ w A Q := by
  have hr := (Polarity.standard g).2
  obtain ⟨M,hM,h⟩ := hr.increment
  have hc := w.observes _ hf c p.tail e hM (h x rfl) hk (fun i => hy _ (w.start i))
  have hz := overhead_pos (a.T 0) C M c hk
  have hu := (w.observe _ hf c).era_top hr rfl hc
  have ht := (Trim.record (w.observe _ hf c) e hr rfl (K := 2*overhead (a.T 0) C K M c+6) (by positivity) hc g.individual).change ha hb hi
  have ht' := fun L (h : ∀ t ≥ a.o.a, Q L t ↔ dial c (f t) < A L) =>
    all p e r _ hu rfl (A L) (Q L) (fun i => h _ (w.begin i)) (fun i => h _ (w.start i))
  exact ⟨congr ht (hQ.mono fun L h => ⟨(ht' L h).1.symm,(ht' L h).2.2.symm⟩),
    estimate (w.observe _ hf c) hr rfl (K := 2*overhead (a.T 0) C K M c+6)
      (by positivity) hc ha (hQ.mono fun L h => (ht' L h).2.1)⟩

end
end Tidal.Tally
