import Tidal.Surge.Width
import Tidal.Near.Level

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Pulse

theorem sweep (a : Train) (i : ℕ) :
    StrictMonoOn (fun t => dir a i*a.o.s t) (arc a i) := Zoom.increasing a i

theorem abs_dir (a : Train) (i : ℕ) (b : ℝ) : |dir a i*b| = |b| := by
  rcases (orientation a i).1 with h|h <;> simp [h]

theorem nonzero (hw : 0 < width a i) (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ width a i) :
    a.o.p t ≠ 0 := by
  have hq : small a i^2 < 1 := pow_lt_one₀ (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -3*width a i < 0)) (by decide)
  have hh := drift ht hs
  intro he
  rw [he,abs_zero,sub_zero] at hh
  exact (mul_lt_of_lt_one_right (a.vpos _) hq).not_ge hh

theorem left_edge (hi : 0 < i) (hw : 0 < width a i) :
    dir a i*a.o.s (beginAt a i) < -width a i := by
  have ht := contains a i
  have hl : beginAt a i ∈ arc a i := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hn := rise a i hl ht ht.1
  simp only [(a.chain i).left,mul_zero] at hn
  by_contra! h
  have hs : |a.o.s (beginAt a i)| ≤ width a i := by
    rw [← abs_dir a i,abs_of_nonpos hn]; linarith
  apply nonzero hw hl hs
  rw [beginAt,if_neg hi.ne']
  exact (top a _).2

theorem right_edge (hw : 0 < width a i) :
    width a i < dir a i*a.o.s (crest a i) := by
  have ht := contains a i
  have hr : crest a i ∈ arc a i := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hn := rise a i ht hr ht.2
  simp only [(a.chain i).left,mul_zero] at hn
  by_contra! h
  apply nonzero hw hr _ (top a i).2
  rw [← abs_dir a i,abs_of_nonneg hn]
  exact h

theorem unique (hi : 0 < i) (hw : 0 < width a i) (hx : |x| ≤ width a i) :
    ∃! t, t ∈ arc a i ∧ a.o.s t = x := by
  have ht := contains a i
  have he : dir a i*x ∈ Icc (dir a i*a.o.s (beginAt a i)) (dir a i*a.o.s (crest a i)) := by
    have h := abs_le.mp ((abs_dir a i x).le.trans hx)
    exact ⟨(left_edge hi hw).le.trans h.1,h.2.trans (right_edge hw).le⟩
  obtain ⟨t,ha,hs⟩ := intermediate_value_Icc (ht.1.trans ht.2)
    (f := fun u => dir a i*a.o.s u)
    (continuousOn_const.mul (a.o.s_cont (active
      (show beginAt a i ∈ arc a i from left_mem_Icc.mpr (ht.1.trans ht.2))) _)) he
  have hd : dir a i ≠ 0 := by rcases (orientation a i).1 with h|h <;> simp [h]
  refine ⟨t,⟨ha,mul_left_cancel₀ hd hs⟩,fun u hu => (sweep a i).injOn hu.1 ha ?_⟩
  exact (congrArg (dir a i*·) hu.2).trans hs.symm

end
end Tidal.Surge
