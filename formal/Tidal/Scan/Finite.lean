import Tidal.Scan.Spacing

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical

/-! A record is known only up to its stopping time. The value at
the stop and all later values can be filled in arbitrarily. -/

open Scan

variable {A C x τ L t : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}
  {σ : ℝ → ℂ} {i : ℕ}

def Scan.recorded (σ : ℝ → ℂ) (T : ℝ) := (Scan.before (mark σ .late) T).ncard

def Scan.transitions (σ : ℝ → ℂ) (T : ℝ) :=
  (Scan.before (fun u => (σ u).im = 0 ∧ (σ u).re < 0) T).ncard

namespace Readings

variable (r : Readings g f)
include r

theorem restricted (hτ : 0 < τ) (hL : 0 < L) (o : Instrument)
    (hs : EqOn σ (f.signal g) (Ico 0 (f.stop g τ L o))) (p : ℂ → Prop) :
    Scan.before (fun u => p (σ u)) (f.stop g τ L o) =
      {u | u ∈ b.life ∧ u < f.stop g τ L o ∧ p (f.signal g u)} := by
  have ht : f.stop g τ L o ≤ b.endTime := by
    cases o
    · exact sub_le_self _ (by positivity)
    exact (r.cutoff τ hτ L hL).1.1.1.2.le
  ext u
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨⟨hu.1,hu.2.trans_le ht⟩,hu.2,hs hu ▸ h⟩
  rintro ⟨hu,hj,h⟩
  have hv : u ∈ Ico 0 (f.stop g τ L o) := ⟨hu.1,hj⟩
  exact ⟨hv,(congrArg p (hs hv)).mpr h⟩

theorem recorded (hτ : 0 < τ) (hL : 0 < L) (o : Instrument)
    (hs : EqOn σ (f.signal g) (Ico 0 (f.stop g τ L o))) :
    Scan.recorded σ (f.stop g τ L o) = b.visible τ L o :=
  (congrArg Set.ncard (r.restricted hτ hL o hs (fun z => z.im = 0 ∧ 1 < z.re))).trans
    ((r.cutoff τ hτ L hL).2.1 o).2

theorem transitions (hτ : 0 < τ) (hL : 0 < L)
    (hs : EqOn σ (f.signal g) (Ico 0 (f.stop g τ L .curvature))) :
    (Scan.transitions σ (f.stop g τ L .curvature):ℝ) = b.raw τ L := by
  unfold Scan.transitions
  rw [r.restricted hτ hL .curvature hs (fun z => z.im = 0 ∧ z.re < 0)]
  exact (r.cutoff τ hτ L hL).2.2.2

theorem completed (hτ : 0 < τ) (hL : 0 < L) (o : Instrument) :
    i < b.visible τ L o ↔ b.beat i < f.stop g τ L o := by
  obtain ⟨hf,he⟩ := (r.cutoff τ hτ L hL).2.1 o
  have hm : StrictMono b.beat := b.finite_lifetime.1
  have hn (j) :
      (b.beat '' (↑(Finset.range j) : Set ℕ)).ncard = j := by
    rw [hm.injective.injOn.ncard_image,Set.ncard_coe_finset,Finset.card_range]
  rw [← he]
  constructor
  · intro hi
    by_contra! h
    have hh : f.bits g (f.stop g τ L o) ⊆ b.beat '' (↑(Finset.range i) : Set ℕ) := by
      rintro _ ⟨hu,hv,hb⟩
      obtain ⟨k,rfl⟩ := (r.crossings _ hu).1.mp hb
      exact ⟨k,Finset.mem_range.mpr (hm.lt_iff_lt.mp (hv.trans_le h)),rfl⟩
    exact hi.not_ge ((Set.ncard_le_ncard hh ((Finset.finite_toSet _).image _)).trans_eq (hn i))
  intro hi
  have hh : b.beat '' (↑(Finset.range (i+1)) : Set ℕ) ⊆ f.bits g (f.stop g τ L o) := by
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨b.beat_in _,(hm.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans_lt hi,?_⟩
    exact (r.crossings _ (b.beat_in _)).1.mpr ⟨_,rfl⟩
  exact (hn _).ge.trans (Set.ncard_le_ncard hh hf)

theorem retained (hs : EqOn σ (f.signal g) (Ico 0 t)) (c : ℕ → Cut)
    (hi : b.beat i < t) :
    Scan.time σ (c i) i = b.stamp (c i) i ∧ word σ c i = b.word i := by
  have ht : b.stamp (c i) i < t := (b.stamp_in (c i) i).2.trans_lt hi
  have hh := r.by_time (c := c i) (i := i) (hs.mono (Icc_subset_Ico_right ht))
  exact ⟨hh.1.csInf_eq,hh.2⟩

theorem retained_length (hs : EqOn σ (f.signal g) (Ico 0 t)) (c : ℕ → Cut)
    (hi : b.beat (i+1) < t) : lengths σ c i = b.length i := by
  have hl : b.beat i < t := (b.finite_lifetime.1 (Nat.lt_succ_self i)).trans hi
  rw [lengths,(r.retained hs c hl).1,(r.retained hs c hi).1]
  have he : Scan.passages σ (b.stamp (c i) i) (b.stamp (c (i+1)) (i+1)) =
      Scan.passages (f.signal g) (b.stamp (c i) i) (b.stamp (c (i+1)) (i+1)) := by
    ext v
    simp only [Scan.passages,mem_ofPred_eq]
    refine and_congr_right fun hv => ?_
    rw [hs (show v ∈ Ico 0 t from
      ⟨(b.on_clock (b.stamp_in (c i) i)).1.trans hv.1.le,
        (hv.2.trans (b.stamp_in _ _).2).trans_lt hi⟩)]
  rw [he]
  exact r.sampled (a := fun k => b.stamp (c k) k) (fun k => b.stamp_in (c k) k) i

/-- Every completed mark and interval is a function of the same
stopped signal, including the complex values used for ranking. -/
theorem recorded_prefix (hτ : 0 < τ) (hL : 0 < L) (o : Instrument)
    (hs : EqOn σ (f.signal g) (Ico 0 (f.stop g τ L o))) (c : ℕ → Cut) :
    let n := Scan.recorded σ (f.stop g τ L o)
    (∀ i < n, Scan.time σ (c i) i = b.stamp (c i) i ∧
      σ (Scan.time σ (c i) i) = f.signal g (b.stamp (c i) i) ∧ word σ c i = b.word i) ∧
    ∀ i, i+1 < n → lengths σ c i = b.length i := by
  dsimp only
  rw [r.recorded hτ hL o hs]
  refine ⟨fun i hi => ?_,fun i hi =>
    r.retained_length hs c ((r.completed hτ hL o).mp hi)⟩
  have ht := (r.completed hτ hL o).mp hi
  obtain ⟨he,hw⟩ := r.retained hs c ht
  refine ⟨he,?_,hw⟩
  rw [he]
  exact hs ⟨(b.on_clock (b.stamp_in (c i) i)).1,(b.stamp_in (c i) i).2.trans_lt ht⟩

end Readings

end
end Tidal.Letter
