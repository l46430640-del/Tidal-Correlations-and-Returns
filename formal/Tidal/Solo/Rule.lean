import Tidal.Scale.Width
import Tidal.Solo.Alternative

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {a b ε : ℝ} {U : ℝ → ℕ → Bool} {R : ℝ → ℕ → ℕ}
  {k n i : ℕ} {test : Decision}

theorem Alternative.indistinguishable (h : Alternative U R a b ε k n)
    (ht : Uses k test) (hi : i ≤ n+3) :
    test ε (U a) (R a) i ↔ test ε (U b) (R b) i := by
  obtain ⟨j,hj,he⟩ := h.same
  have hw : U a = U b := by
    funext t
    exact not_ne_iff.mp fun hn => by have := (he.2.2 t).mp hn; omega
  rw [hw]
  exact ht _ _ _ _ _ fun t ht => he.2.1 t (by omega)

/-- The two required reporting intervals are disjoint. -/
theorem Alternative.failure (h : Alternative U R a b ε k n) (ht : Uses k test) :
    ¬ (Timely 2 test ε (U a) (R a) (R (a+ε)) ∧ Timely 2 test ε (U b) (R b) (R (b+ε))) := by
  rintro ⟨⟨i,hi,hl,_⟩,j,hj,_,hu⟩
  rw [h.later] at hl
  rw [h.earlier] at hu
  exact hi.2 j (by omega) ((h.indistinguishable ht (by omega : j ≤ n+3)).mpr hj.1)

/-- Every successful three-position rule must ring at exactly n+3
in both comparisons. -/
theorem Alternative.forced (h : Alternative U R a b ε k n) (ht : Uses k test)
    (ha : Timely 3 test ε (U a) (R a) (R (a+ε)))
    (hb : Timely 3 test ε (U b) (R b) (R (b+ε))) :
    First (test ε (U a) (R a)) (n+3) ∧ First (test ε (U b) (R b)) (n+3) := by
  obtain ⟨i,hi,hl,_⟩ := ha
  obtain ⟨j,hj,_,hu⟩ := hb
  rw [h.later] at hl
  rw [h.earlier] at hu
  have hh := (h.indistinguishable ht hu).mpr hj.1
  have hm : i ≤ j := le_of_not_gt fun he => hi.2 j he hh
  rw [show i = n+3 by omega] at hi
  rw [show j = n+3 by omega] at hj
  exact ⟨hi,hj⟩

theorem Alternative.rings (h : Alternative U R a b ε k n)
    (ha : Local (R a) (R (a+ε)) ε) (hb : Local (R b) (R (b+ε)) ε) :
    bell (R a) ε = n+3 ∧ bell (R b) ε = n+3 := by
  have ht : Uses k rule :=
    fun e u r s i hh => only_counts e u r s i fun j hj => hh j (by omega)
  obtain ⟨hx,hy⟩ := h.forced ht (ha.timely _) (hb.timely _)
  exact ⟨first_eq hx,first_eq hy⟩

end
end Tidal.Solo
