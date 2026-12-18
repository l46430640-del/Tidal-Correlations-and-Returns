import Tidal.Scan.Clock
import Tidal.Science.Readings

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical

open Scan

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

namespace Readings
variable (r : Readings g f)
include r

theorem marked {t : ℝ} (ht : t ∈ b.life) (c : Cut) :
    mark (f.signal g) c t ↔ ∃ k, t = b.stamp c k := by
  cases c
  case late => exact (r.crossings t ht).1
  constructor
  · rintro ⟨hu,hv⟩
    change (f.signal g t).re < -4 at hv
    obtain ⟨i,hi,rfl⟩ := (r.crossings _ ht).2.mp ⟨hu,by linarith⟩
    obtain ⟨s,⟨hs,ht'⟩,hh⟩ := (r.negative _ hi).1.mp hv
    have hh' : s ∈ b.life := ⟨ht.1.trans hs.le,ht'.trans (b.hit_in _).2⟩
    obtain ⟨k,rfl⟩ := (r.crossings _ hh').1.mp hh
    obtain ⟨_,hl,hr⟩ := b.paired_event k
    have he : i = b.j k := le_antisymm
      (Nat.le_of_lt_succ (b.pulses_strict.lt_iff_lt.mp (hs.trans hr)))
      (Nat.le_of_lt_succ (b.pulses_strict.lt_iff_lt.mp (hl.trans ht')))
    exact ⟨k,congrArg b.pulse he⟩
  rintro ⟨k,rfl⟩
  have hi := (b.paired_event k).1
  exact ⟨((r.crossings _ ht).2.mpr ⟨_,hi,rfl⟩).1,(r.negative _ hi).1.mpr
    ⟨_,b.in_advance k,(r.crossings _ (b.beat_in k)).1.mpr ⟨k,rfl⟩⟩⟩

theorem symbol (c : Cut) (k : ℕ) : high c (f.signal g (b.stamp c k)) = b.word k := by
  apply Bool.eq_iff_iff.mpr
  rw [(r.read k).1]
  cases c
  · exact decide_eq_true_iff.trans ((r.negative _ (b.paired_event k).1).2.2 _
      ⟨b.in_advance k,(r.crossings _ (b.beat_in k)).1.mpr ⟨k,rfl⟩⟩)
  exact decide_eq_true_iff

/-- No value of the signal after the marker being decoded enters
the result. This includes any continuation beyond the lifetime. -/
theorem by_time {σ : ℝ → ℂ} {i : ℕ} {c : Cut}
    (hs : EqOn σ (f.signal g) (Icc 0 (b.stamp c i))) :
    IsLeast (ranked (mark σ c) i) (b.stamp c i) ∧
      high c (σ (Scan.time σ c i)) = b.word i := by
  have hp k := b.on_clock (b.stamp_in c k)
  have h : IsLeast (ranked (mark σ c) i) (b.stamp c i) := by
    refine Scan.count (b.stamp_ordered c) (fun k => (hp k).1) i ?_
    intro u hu
    unfold mark
    rw [hs hu]
    exact r.marked ⟨hu.1,hu.2.trans_lt (hp i).2⟩ c
  refine ⟨h,?_⟩
  rw [Scan.time,h.csInf_eq,hs (right_mem_Icc.mpr (hp i).1),r.symbol]

theorem stamps (c : Cut) (i : ℕ) : Scan.time (f.signal g) c i = b.stamp c i :=
  (r.by_time (i := i) (c := c) (σ := f.signal g) (fun _ _ => rfl)).1.csInf_eq

theorem bits (c : ℕ → Cut) : Scan.word (f.signal g) c = b.word :=
  funext fun i => (r.by_time (i := i) (c := c i) (σ := f.signal g) (fun _ _ => rfl)).2

end Readings

end
end Tidal.Letter
