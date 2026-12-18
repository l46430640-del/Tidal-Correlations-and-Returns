import Tidal.Cutoff.Interleave

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

/-! Explicit cardinalities of sets of times. A cutoff exactly
on an event does not include that event. -/

open Timing Duration

def times (a : Train) (θ : ℝ → ℝ) (P : ℝ → Prop) (E : Polar → Prop) :=
  {t | a.o.a ≤ t ∧ P t ∧ E (body a θ t)}

variable {a : Train} {θ : ℝ → ℝ} {t C δ τ L x : ℝ} {j : ℕ → ℕ} {w : Schedule a j}

theorem enumeration {P E : ℝ → Prop} {b : ℝ} {m n : ℕ} {f : ℕ → ℝ}
    (hc : ∀ t, b ≤ t → (E t ↔ ∃ i, m ≤ i ∧ t = f i))
    (hf : StrictMono f) (hb : ∀ i, b ≤ f i)
    (he : ∀ i, P (f i) ↔ i < n) : {t | b ≤ t ∧ P t ∧ E t}.ncard = n-m := by
  have hh : {t | b ≤ t ∧ P t ∧ E t} = f '' (↑(Finset.Ico m n) : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨ht,hp,hh⟩
      obtain ⟨i,hi,rfl⟩ := (hc _ ht).mp hh
      exact ⟨i,Finset.mem_Ico.mpr ⟨hi,(he _).mp hp⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hu,hv⟩ := Finset.mem_Ico.mp hi
    exact ⟨hb _,(he _).mpr hv,(hc _ (hb _)).mpr ⟨i,hu,rfl⟩⟩
  rw [hh,hf.injective.injOn.ncard_image,Set.ncard_coe_finset,Nat.card_Ico]

namespace Track
variable (p : Track a θ C δ) (r : Record a j θ w) (hc : Chain a x j C)
include p r hc

theorem positives (τ : ℝ) (hL : 1 < log L) :
    (times a θ (· < cutoff a.o θ τ L) finish).ncard = (p.stream w τ).bitsAt L := by
  rw [← Nat.sub_zero ((p.stream w τ).bitsAt L)]
  refine enumeration (f := w.bit) (fun t ht => ?_) (r.chronology hc p.full).2.1 w.start ?_
  · simp only [r.all_bits (p.launch.le.trans ht),Nat.zero_le,true_and]
  intro i
  exact ((p.prior_iff (τ := τ) (w.start i) hL).symm.trans
    (index_iff (p.stream w τ).bits (p.events r hc τ)).symm)

theorem negatives (τ : ℝ) (hL : 1 < log L) :
    (times a θ (· < cutoff a.o θ τ L) passage).ncard = (p.stream w τ).total (sL L) := by
  refine enumeration (f := w.hit) (fun t ht => r.all_pass (p.launch.le.trans ht))
    (r.chronology hc p.full).1 w.begin ?_
  intro i
  exact ((p.prior_iff (τ := τ) (w.begin i) hL).symm.trans
    (index_iff (p.stream w τ).pulses ((p.stream w τ).passage_top (p.events r hc τ))).symm)

theorem proper_count {v : ℝ → Particle.Velocity} (hv : Particle.Geodesic a.o θ v)
    (hτ : 0 < τ) (hl : 0 < L) (hL : 1 < log L) :
    (times a θ (fun t => τ/L < Duration.left a.o θ v t) finish).ncard =
      (w.watch p.tail hv τ).bitsAt L := by
  have he := (r.prefixTimes hc).2
  have ht : Tendsto (w.watch p.tail hv τ).era atTop atTop := by
    have hh : Tendsto (fun i => log τ + -log (Duration.left a.o θ v (w.bit i))) atTop atTop := by
      apply tendsto_atTop_add_const_left
      exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(vanishes p.tail hv).comp he,.of_forall fun i =>
          ((finishes p.tail hv).2 _ (hv.zero.ge.trans (w.start i))).1⟩))
    exact tendsto_log_atTop.comp (tendsto_atTop_mono (fun _ => le_max_right 1 _) hh)
  rw [← Nat.sub_zero ((w.watch p.tail hv τ).bitsAt L)]
  refine enumeration (f := w.bit) (fun t ht => ?_) (r.chronology hc p.full).2.1 w.start ?_
  · simp only [r.all_bits (p.launch.le.trans ht),Nat.zero_le,true_and]
  intro i
  exact (w.watch_lt p.tail hv hτ hl hL i).symm.trans
    (index_iff (w.watch p.tail hv τ).bits ht).symm

end Track

def passages (a : Train) (θ : ℝ → ℝ) (b : ℝ) :=
  times a θ (· < stop (measure a.o θ) a.o.a (log b)) passage

theorem two {k : ℕ → ℕ} {y b d : ℝ} {η : ℝ → ℝ} {v : Schedule a k}
    (p : Track a θ C δ) (q : Track a η C d)
    (r : Record a j θ w) (s : Record a k η v) (hc : Chain a x j C) (hd : Chain a y k C)
    (hb : 0 < b) :
    |((passages a θ b).ncard:ℝ)-(passages a η b).ncard| ≤ 2 := by
  let τ := exp 2/b
  have hl : 1 < log (exp 2) := by rw [log_exp]; norm_num
  have he : log (exp 2)-log τ = log b := by
    rw [show τ = exp 2/b from rfl, log_div (exp_pos _).ne' hb.ne']
    ring
  have h1 := p.negatives r hc τ hl
  have h2 := q.negatives s hd τ hl
  rw [cutoff,he] at h1 h2
  rw [passages,passages,h1,h2]
  exact synchronized p q r s hc hd τ (exp 2)

end
end Tidal.Cutoff
