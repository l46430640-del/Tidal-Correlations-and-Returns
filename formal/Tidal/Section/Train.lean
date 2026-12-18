import Tidal.Section.Sizes

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

variable {c C : ℝ} {x : State} {a : Shadow.Train} {u : Base} {l m : ℝ}

theorem Crossing.sizes (h : Crossing c x) (hc : 0 < c) (g : Large c C (x 0)) (hz : x 1 = 0) :
    1 ≤ Flux.speed x * (x 0)^2 ∧ 1 ≤ (1-reading x)*x 0 ∧
    1 ≤ x 0 * |reading x-1/2| ∧ 1 ≤ x 0 * |reading x-cutLevel| := by
  have hp := zero_lt_one.trans (one_lt_two.trans_le g.time)
  have hh := (reading_eq hz ((low_pos hc g.time).trans_le h.speed)).1
  obtain ⟨hv,_,hw⟩ := g.power hc
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right h.speed (sq_nonneg _)),?_,
    hw.trans (mul_le_mul_of_nonneg_left h.middle hp.le),
    hw.trans (mul_le_mul_of_nonneg_left h.right hp.le)⟩
  simpa only [abs_of_neg (sub_neg.mpr hh.2),neg_sub,mul_comm] using
    hw.trans (mul_le_mul_of_nonneg_left h.left hp.le)

theorem polynomials (hc : 0 < c) (ha : Selection.Launch a x) (h : x ∈ region c C)
    (hg : ∀ T ≥ x 0, Large c C T) :
    Transverse.Polynomial a C ∧ ∀ i, 1 ≤ a.T i*|a.r i-cutLevel| := by
  have hb (t : ℝ) (ht : 0 ≤ t) : Density c C (chart a.o t) ∧ Large c C (a.o.T t) := by
    have hv := h t ht
    rw [path ha.start ha.chart_zero ht] at hv
    exact ⟨hv,hg _ (by rw [← ha.T_eq,Train.T,ha.zero]; exact a.o.T_le ha.start.le ht)⟩
  have h1 (t : ℝ) (ht : 0 ≤ t) :
      a.o.T t*a.o.h t ≤ C ∧ 8*a.o.h t ≤ a.o.T t*a.o.n t ∧
      1 ≤ a.o.n t^10*a.o.T t^11 ∧ Transverse.ψ a.o t^10 ≤ a.o.T t^11 := by
    have hv := (hb t ht).1.sizes hc (hb t ht).2
    rw [chart_h (ha.start.le.trans ht),chart_n (ha.start.le.trans ht)] at hv
    exact hv
  have hz (i : ℕ) := ha.start.ge.trans (a.starts i)
  have h2 (i : ℕ) := ((hb _ (hz i)).1.crossing (a.chain i).left).sizes hc
    (hb _ (hz i)).2 (a.chain i).left
  refine ⟨⟨⟨fun i => (h1 _ (hz i)).1,fun i => (h2 i).1,fun i => ?_,?_⟩,ha.start,ha.zero,
    fun t ht => (h1 t ht).2.2.1,fun t ht => (h1 t ht).2.2.2,fun i => ?_⟩,fun i => ?_⟩
  · simpa only [Selection.read_chart] using! (h2 i).2.1
  · rw [ha.zero]; exact fun t ht => (h1 t ht).2.1
  · simpa only [Selection.read_chart] using! (h2 i).2.2.1
  · simpa only [Selection.read_chart] using! (h2 i).2.2.2

theorem reading_eq_r (ha : Selection.Launch a (Selection.datum u l)) :
    a.r 0 = r u l := by
  rw [r,← ha.chart_zero,← ha.zero,Selection.read_chart]

theorem log_at (ha : Selection.Launch a (Selection.datum u l)) : log (a.o.n 0) = l :=
  congrFun ha.chart_zero 3

theorem same {b : Shadow.Train} (ha : Selection.Launch a (Selection.datum u l))
    (hb : Selection.Launch b (Selection.datum u m)) :
    Transverse.Same a.o b.o := by
  refine ⟨ha.start,hb.start,?_,?_,?_,?_⟩
  · rw [← a.o.area_eq ha.start.le,← b.o.area_eq hb.start.le]
    have he : a.o.T 0 = b.o.T 0 := (congrFun ha.chart_zero 0).trans (congrFun hb.chart_zero 0).symm
    rw [he]
  · exact (congrFun ha.chart_zero 1).trans (congrFun hb.chart_zero 1).symm
  · exact (congrFun ha.chart_zero 2).trans (congrFun hb.chart_zero 2).symm
  · have he : log (a.o.φ 0) = log (b.o.φ 0) :=
      (congrFun ha.chart_zero 4).trans (congrFun hb.chart_zero 4).symm
    exact log_injOn_pos (a.o.φpos ha.start.le) (b.o.φpos hb.start.le) he

end
end Tidal.Section
