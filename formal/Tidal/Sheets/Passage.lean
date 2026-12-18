import Tidal.Sheets.Chord

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! An exact test at the actual area time. A constant stretch of a
causal parametrization still counts as just one spacetime point. -/

def enters (a : Train) (j : ℕ) := a.o.T (beginAt a j)
def leaves (a : Train) (j : ℕ) := a.o.T (crest a j)
def sight (o : Orbit) (T x : ℝ) := S (pose o (Causal.parameter o T) x)

variable {a : Train} {j : ℕ} {δ x y A B : ℝ} {b : Bool}

theorem start_le (a : Train) (j : ℕ) : a.o.a ≤ beginAt a j :=
  active (left_mem_Icc.mpr ((contains a j).1.trans (contains a j).2) : beginAt a j ∈ arc a j)

theorem launched (a : Train) (j : ℕ) : a.o.T a.o.a ≤ enters a j :=
  a.o.T_le le_rfl (start_le a j)

theorem located (ht : A ∈ Icc (enters a j) (leaves a j)) :
    Causal.parameter a.o A ∈ arc a j := by
  have hp := Causal.parameter_mem a.o A
  have he := Causal.parameter_eq ((launched a j).trans ht.1)
  have hu : a.o.a ≤ crest a j := (active (contains a j)).trans (contains a j).2
  exact ⟨(a.o.T_strict.le_iff_le (start_le a j) hp).mp (ht.1.trans_eq he.symm),
    (a.o.T_strict.le_iff_le hp hu).mp (he.trans_le ht.2)⟩

theorem Sweep.read (h : Sweep a j δ) (p : present a j b)
    (ht : A ∈ Icc (enters a j) (leaves a j)) (hx : 2*δ ≤ |sin x|) :
    cut b (sight a.o A x) ↔ light a.o A = graph a j b x := by
  have hk := located ht
  have ht' := occurrence h.checked p (h.margin hx)
  have he : light a.o A = epoch a.o (Causal.parameter a.o A) := by
    rw [epoch,Causal.parameter_eq ((launched a j).trans ht.1)]
  rw [he,graph,(strict_epoch a.o).injOn.eq_iff (active hk) (active ht'.1),
    ← face_iff h.checked p (h.margin hx),face,and_iff_right hk]
  rfl

structure Walk (a : Train) (j : ℕ) (δ : ℝ) (T θ : ℝ → ℝ) (s t : ℝ) : Prop where
  order : s ≤ t
  start : T s = enters a j
  stop : T t = leaves a j
  ht : ContinuousOn T (Icc s t)
  hx : ContinuousOn θ (Icc s t)
  safe : ∀ u ∈ Icc s t, 2*δ ≤ |sin (θ u)|
  speed : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v →
    |θ v-θ u| ≤ light a.o (T v) - light a.o (T u)

variable {T θ : ℝ → ℝ} {s t u v : ℝ}

theorem Walk.within (w : Walk a j δ T θ s t) (hu : u ∈ Icc s t) :
    T u ∈ Icc (enters a j) (leaves a j) := by
  rw [← w.start,← w.stop]
  exact ⟨(strict_light a.o).le_iff_le.mp (sub_nonneg.mp
    ((abs_nonneg _).trans (w.speed _ (left_mem_Icc.mpr w.order) _ hu hu.1))),
    (strict_light a.o).le_iff_le.mp (sub_nonneg.mp
    ((abs_nonneg _).trans (w.speed _ hu _ (right_mem_Icc.mpr w.order) hu.2)))⟩

variable (h : Sweep a j δ) (p : present a j b) (w : Walk a j δ T θ s t)
include h p w

theorem Walk.crosses : ∃ u ∈ Ioo s t, cut b (sight a.o (T u) (θ u)) := by
  have hc : ContinuousOn (fun u => light a.o (T u) - graph a j b (θ u)) (Icc s t) :=
    (((Causal.smooth_radius _ _).continuous.comp_continuousOn w.ht).sub
      ((h.lipschitz p).continuousOn.comp w.hx w.safe))
  have hl := (h.bounds p (w.safe _ (left_mem_Icc.mpr w.order))).1
  have hr := (h.bounds p (w.safe _ (right_mem_Icc.mpr w.order))).2
  have hi : 0 ∈ Ioo (light a.o (T s)-graph a j b (θ s)) (light a.o (T t)-graph a j b (θ t)) := by
    rw [w.start,w.stop]
    exact ⟨sub_neg.mpr hl,sub_pos.mpr hr⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo w.order hc hi
  have ht := Ioo_subset_Icc_self hu
  exact ⟨u,hu,(h.read p (w.within ht) (w.safe _ ht)).mpr (sub_eq_zero.mp he)⟩

theorem Walk.one (hu : u ∈ Icc s t) (hv : v ∈ Icc s t)
    (cu : cut b (sight a.o (T u) (θ u))) (cv : cut b (sight a.o (T v) (θ v))) :
    T u = T v ∧ θ u = θ v := by
  rw [h.read p (w.within hu) (w.safe _ hu)] at cu
  rw [h.read p (w.within hv) (w.safe _ hv)] at cv
  have hm : |θ v-θ u| ≤ |light a.o (T v)-light a.o (T u)| := by
    rcases le_total u v with he|he
    · exact (w.speed u hu v hv he).trans (le_abs_self _)
    rw [abs_sub_comm,abs_sub_comm (light a.o _)]
    exact (w.speed v hv u hu he).trans (le_abs_self _)
  rw [cu,cv] at hm
  have hy := not_not.mp fun hn => (h.chord p (w.safe _ hu) (w.safe _ hv) hn).not_ge hm
  rw [hy] at cu
  exact ⟨(strict_light _).injective (cu.trans cv.symm),hy⟩

end
end Tidal.Sheets
