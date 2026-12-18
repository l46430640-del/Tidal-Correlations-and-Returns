import Tidal.Counting.Record

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

open BianchiIX

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ → ℕ} {t u x δ C : ℝ} {i k : ℕ}
  {w : Duration.Schedule a j}

def readBit (a : Train) (θ : ℝ → ℝ) (t : ℝ) : Bool := decide (one (body a θ t))

namespace Record
variable (r : Record a j θ w)
include r

theorem chronology (hc : Timing.Chain a x j C) (h : complete a θ δ) :
    StrictMono w.hit ∧ StrictMono w.bit ∧
    ∀ k, w.hit (j k) < w.bit k ∧ w.bit k < w.hit (j k+1) := by
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_,?_,?_⟩
  · have hl := w.partialHit
    have hh := r.hit (i+1) (by omega)
    have hn := (h (i+1)).endpoints.1 (by omega)
    obtain ⟨_,_,_,_,hy,_⟩ := (h _).at_pass hh.1 hh.2
    have he : beginAt a (i+1) < w.hit (i+1) := hh.1.1.lt_of_ne (fun he =>
      hy.not_ge (by rw [← he]; exact hn.le))
    exact (r.hitArc i).2.trans_lt ((begin_succ a i).ge.trans_lt he)
  · exact fun i k hik => Pulse.sorted h (hc.increasing hik) (r.bit i).1 (r.bit k).1 (.inr (r.bit i).2)
  intro k
  have hj := first_two hc k
  have h0 := w.partialHit
  exact ⟨(h _).earlier (r.hit _ (by omega)) (r.bit k),
    Pulse.sorted h (Nat.lt_succ_self _) (r.bit k).1 (r.hitArc _) (.inr (r.bit k).2)⟩

theorem all_pass (ht : a.z 0 ≤ t) :
    passage (body a θ t) ↔ ∃ i, w.initial ≤ i ∧ t = w.hit i := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := cover ht
    exact ⟨i,r.hits i t ⟨hi,he⟩⟩
  rintro ⟨i,hi,rfl⟩
  exact (r.hit i hi).2

theorem all_bits (ht : a.z 0 ≤ t) : finish (body a θ t) ↔ ∃ k, t = w.bit k := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := cover ht
    obtain ⟨k,_,hk⟩ := r.ends i t ⟨hi,he⟩
    exact ⟨k,hk⟩
  rintro ⟨k,rfl⟩
  exact (r.bit k).2

theorem between (hc : Timing.Chain a x j C) (h : complete a θ δ) (k i : ℕ) :
    w.bit k < w.hit i ∧ w.hit i < w.bit (k+1) ↔ j k < i ∧ i ≤ j (k+1) := by
  obtain ⟨_,_,hl⟩ := r.chronology hc h
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨lt_of_not_ge fun h => (h1.trans_le (w.ordered h)).not_ge (hl k).1.le,
      le_of_not_gt fun h => (h2.trans (hl (k+1)).2).not_ge (w.ordered h)⟩
  rintro ⟨h1,h2⟩
  exact ⟨(hl k).2.trans_le (w.ordered h1),(w.ordered h2).trans_lt (hl (k+1)).1⟩

theorem lengths (hc : Timing.Chain a x j C) (h : complete a θ δ) (k : ℕ) :
    ((Finset.Ioc (j k) (j (k+1))).card = Entropy.digit x k) ∧
    ∀ i, i ∈ Finset.Ioc (j k) (j (k+1)) ↔ w.bit k < w.hit i ∧ w.hit i < w.bit (k+1) := by
  refine ⟨by rw [Nat.card_Ioc]; exact hc.lengths k,fun i => ?_⟩
  rw [Finset.mem_Ioc,r.between hc h]

theorem read (hc : Timing.Chain a x j C) (h : complete a θ δ) (k : ℕ) :
    one (body a θ (w.bit k)) ↔ gaussMap^[k] x < √2-1 := by
  obtain ⟨_,_,_,_,_,_,hb⟩ := (h _).at_end (r.bit k).1 (r.bit k).2
  exact hb.trans (hc.bits k)

theorem prefixTimes (hc : Timing.Chain a x j C) :
    Tendsto w.hit atTop atTop ∧ Tendsto w.bit atTop atTop := by
  have hz := Orbit.sequence_atTop a.chain
  have hh : Tendsto w.hit atTop atTop := tendsto_atTop_mono
    (fun i => (arc_slot (r.hitArc i)).1) (hz.comp (tendsto_sub_atTop_nat 1))
  exact ⟨hh,tendsto_atTop_mono (fun k => (w.interlace k).1) (hh.comp hc.increasing.tendsto_atTop)⟩

end Record

end
end Tidal.Pulse
