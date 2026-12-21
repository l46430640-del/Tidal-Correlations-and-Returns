import Tidal.Passage.Recurrence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

theorem arc_late {P : ℕ → Prop} (a : Train) (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ t in atTop, ∀ i, t ∈ arc a i → P i := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (a.z m)] with t ht i hi
  exact hm _ (Nat.le_of_lt_succ ((zeroes a).lt_iff_lt.mp (ht.trans_le (arc_slot hi).2)))

theorem summit {v : ℝ} (h : Peak a i v θ) (ht : t ∈ arc a i) :
    IsLocalMax (fun u => U a.o u θ) t ↔ t = v := by
  refine ⟨fun hm => ?_,fun ht => ht.symm ▸ Eventually.of_forall h.strict.1⟩
  have hd (x : ℝ) : |Taub.ξ (a.o.s x) θ| =
      |dir a i*a.o.s x-dir a i*a.o.s v| := by
    rw [← mul_sub,abs_dir,Taub.ξ,eq_neg_of_add_eq_zero_left h.middle,sub_neg_eq_add]
  have he : ∀ᶠ u in 𝓝 t,
      |dir a i*a.o.s t-dir a i*a.o.s v| ≤ |dir a i*a.o.s u-dir a i*a.o.s v| := by
    filter_upwards [hm] with u hu
    by_contra! hn
    rw [← hd,← hd] at hn
    have hc : cone (a.o.s u) θ < cone (a.o.s t) θ := by
      rw [(Taub.shifted h.away _).1,(Taub.shifted h.away _).1]
      exact mul_lt_mul_of_pos_left (cosh_lt_cosh.mpr hn) (abs_pos.mpr h.away)
    exact (one_div_lt_one_div_of_lt (root_pos ..)
      (sqrt_lt_sqrt (cone_pos ..).le hc)).not_ge hu
  have hs := (Surge.sweep a i)
  have hv := h.arc
  rcases lt_trichotomy t v with htv|h|hvt
  · obtain ⟨u,hu,ht',hu'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
      (Ioo_mem_nhdsGT htv)).exists
    have hw : u ∈ arc a i := ⟨ht.1.trans ht'.le,hu'.le.trans hv.2⟩
    rw [abs_of_neg (sub_neg.mpr (hs ht hv htv)),
      abs_of_neg (sub_neg.mpr (hs hw hv hu'))] at hu
    linarith only [hu,hs ht hw ht']
  · exact h
  obtain ⟨u,hu,ht',hu'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Iio t))).and
    (Ioo_mem_nhdsLT hvt)).exists
  have hw : u ∈ arc a i := ⟨hv.1.trans ht'.le,hu'.le.trans ht.2⟩
  rw [abs_of_pos (sub_pos.mpr (hs hv ht hvt)),
    abs_of_pos (sub_pos.mpr (hs hv hw ht'))] at hu
  linarith only [hu,hs hw ht hu']

theorem all_peaks (a : Train) (ha : sin θ ≠ 0) :
    ∀ᶠ t in atTop, IsLocalMax (fun u => U a.o u θ) t ↔
      ∃ i, Peak a i t θ := by
  filter_upwards [arc_late a (peaks a ha),eventually_ge_atTop (a.z 0)] with t ht hl
  obtain ⟨i,hi⟩ := cover hl
  exact ⟨fun hm => ⟨i,((summit (ht i hi) hi).mp hm).symm ▸ ht i hi⟩,
    fun ⟨_,hp⟩ => (summit hp hp.arc).mpr rfl⟩

end
end Tidal.Passage
