import Tidal.Cluster.Block
import Tidal.Scale.Contrast
import Tidal.Rival.Density

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- A window of tails spelling a prescribed finite word. -/
theorem word_room (u : ℕ → ℕ+) (k : ℕ) :
    ∃ r ∈ Ioo (0:ℝ) 1,
      ∃ c ∈ Icc (2*r) (1-2*r), ∀ x n, Point x → |gaussMap^[n] x-c| ≤ 2*r →
        ∀ i < k, digit x (n+i) = (u i:ℕ) := by
  let c := gaussCode u
  have h := Pattern.code_point u
  obtain ⟨ha,hb⟩ := Scale.margins h 0
  simp [branch,digitPrefix,gaussWord] at ha hb
  have hl := len_mono c (show 2 ≤ k+2 by omega)
  have ht := len_pos c (k+2)
  refine ⟨len c (k+2)/2,⟨half_pos ht,by linarith⟩,c,⟨by linarith,by linarith⟩,?_⟩
  intro x n hx he
  apply Scale.cylinder_digits hx
  apply Scale.inside h
  rw [abs_sub_comm]
  linarith only [he,ht]

variable {x y : ℝ} {q p : ℕ} {f : ℝ → ℝ} {E : Set ℝ}

/-- j more one-bits followed by a zero. -/
def Delay (y : ℝ) (p j : ℕ) :=
  (∀ i ∈ Ico p (p+j), 3 ≤ digit y i) ∧ digit y (p+j) = 1

theorem delayed (ha : Rival.Reaches (f '' E) x) (hf : ∀ l ∈ E, Point (f l)) (j : ℕ) :
    ∀ᶠ i in atTop, ∃ l ∈ E, Agree (i+1) x (f l) ∧ Delay (f l) (i+1) j := by
  let u (t : ℕ) : ℕ+ := if t < j then 3 else 1
  obtain ⟨r,hr,c,hc,hw⟩ := word_room u (j+1)
  filter_upwards [ha (c-r) (c+r) (by linarith [hr.1,hc.1])
    (by linarith [hr.1,hc.2]) (by linarith [hr.1])] with i hi
  obtain ⟨_,⟨l,hl,rfl⟩,he,hg⟩ := hi
  have hd := hw _ (i+1) (hf l hl) (abs_le.mpr
    ⟨by linarith [hg.1,hr.1],by linarith [hg.2,hr.1]⟩)
  refine ⟨l,hl,he,?_,by rw [hd _ (by omega)]; simp [u]⟩
  rintro t ⟨ht,hv⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [hd a (by omega)]
  simp [u,show a < j by omega]

theorem alternatives (ha : Rival.Reaches (f '' E) x) (hf : ∀ l ∈ E, Point (f l)) (q : ℕ) :
    ∀ᶠ i in atTop, ∃ l : Fin (q+1) → ℝ, ∀ j, l j ∈ E ∧
      Agree (i+1) x (f (l j)) ∧ Delay (f (l j)) (i+1) j.val := by
  filter_upwards [eventually_all.mpr fun j : Fin (q+1) => delayed ha hf j.val] with i hi
  exact Classical.skolem.mp hi

end
end Tidal.Cluster
