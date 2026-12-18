import Tidal.Scan.Printed

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical

open Scan
variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

namespace Readings
variable (r : Readings g f) {k : ℕ} {t u : ℝ}
include r

theorem gap : Scan.passages (f.signal g) (b.lead k) (b.beat k) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨⟨hl,hr⟩,hv⟩
  obtain ⟨i,_,rfl⟩ := (r.crossings v (b.on_clock ⟨hl.le,hr⟩)).2.mp hv
  exact (Nat.not_lt_of_ge (b.pulses_strict.lt_iff_lt.mp hl))
    (b.pulses_strict.lt_iff_lt.mp (hr.trans_lt (b.in_advance k).2))

/-- Every time in the sampling interval gives the same passage
count. Include the right endpoint, exclude the left one. -/
theorem relocate (ht : t ∈ b.windowAt k) (hu : u ∈ b.windowAt (k+1)) :
    Scan.passages (f.signal g) t u = f.era g k := by
  have hn (j) (v) (h : (f.signal g v).im = 0 ∧ (f.signal g v).re < 0)
      (hl : b.lead j < v) : b.beat j < v := by
    by_contra! h'
    have hs : v ∈ Scan.passages (f.signal g) (b.lead j) (b.beat j) := ⟨⟨hl,h'⟩,h⟩
    rw [r.gap] at hs
    exact hs
  ext v
  constructor
  · rintro ⟨⟨hl,hr⟩,hv⟩
    refine ⟨⟨hn k v hv (ht.1.trans_lt hl),(hr.trans hu.2).lt_of_ne ?_⟩,hv⟩
    rintro rfl
    exact lt_irrefl _ (hn (k+1) _ hv (b.in_advance _).1)
  rintro ⟨⟨hl,hr⟩,hv⟩
  exact ⟨⟨ht.2.trans_lt hl,(le_of_not_gt fun he => hr.not_ge (hn _ _ hv he).le).trans hu.1⟩,hv⟩

theorem sampled {a : ℕ → ℝ} (ht : ∀ i, a i ∈ b.windowAt i) (i : ℕ) :
    (Scan.passages (f.signal g) (a i) (a (i+1))).ncard = b.length i := by
  rw [r.relocate (ht i) (ht (i+1)),(r.read i).2.2.1]

theorem digits (c : ℕ → Cut) : lengths (f.signal g) c = b.length := by
  funext i
  rw [lengths,r.stamps,r.stamps]
  exact r.sampled (a := fun k => b.stamp (c k) k) (fun k => b.stamp_in (c k) k) i

end Readings

end
end Tidal.Letter
