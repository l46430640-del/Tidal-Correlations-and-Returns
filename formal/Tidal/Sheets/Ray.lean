import Tidal.Sheets.Passage

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! A causal curve on the actual metric need only be absolutely
continuous, with causal tangent almost everywhere. -/

open Causal (Ray Window)
open Domain (Clear)

variable {a : Train} {j : ℕ} {T θ : ℝ → ℝ} {s t u v C β δ c y : ℝ}
  {g : Weaver.Metric} {b : Bool}

theorem restrict (r : Ray g T θ s t) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (h : u ≤ v) :
    Ray g T θ u v := by
  have hi : uIcc u v ⊆ uIcc s t := by
    rw [uIcc_of_le r.order,uIcc_of_le h]
    exact Icc_subset_Icc hu.1 hv.2
  exact ⟨h,r.time.mono hi,r.angle.mono hi,
    r.causal.mono fun _ ht hq => ht (Icc_subset_Icc hu.1 hv.2 hq)⟩

structure Trip (a : Train) (j : ℕ) (g : Weaver.Metric) (β δ : ℝ)
    (T θ : ℝ → ℝ) (s t : ℝ) : Prop extends Ray g T θ s t where
  before : T s = enters a j
  after : T t = leaves a j
  arc : Clear β δ (T s,θ s)

variable (m : Window g a.o C β δ c) (r : Trip a j g β δ T θ s t)
include m r

theorem Trip.clear (hu : u ∈ Icc s t) : 3*δ < β*sin (θ u) := by
  have h := (r.toRay.prefix hu).stays m.regular m.controlled m.sign m.small
    ((launched a j).trans_eq r.before.symm) r.arc c m.match_on
  exact (lt_add_of_pos_right _ (reach_pos _)).trans h

theorem Trip.walk : Walk a j δ T θ s t := by
  have ht : a.o.T a.o.a ≤ T s := (launched a j).trans_eq r.before.symm
  have hv (u : ℝ) (hu : u ∈ Icc s t) :=
    (r.toRay.prefix hu).stays m.regular m.controlled m.sign m.small ht r.arc c m.match_on
  refine ⟨r.order,r.before,r.after,by simpa only [uIcc_of_le r.order] using r.time.continuousOn,
    by simpa only [uIcc_of_le r.order] using r.angle.continuousOn,?_,?_⟩
  · intro u hu
    have hh := le_abs_self (β*sin (θ u))
    rw [abs_mul,m.sign,one_mul] at hh
    have hd : 0 < δ := (reach_pos _).trans m.small
    linarith only [hh,r.clear m hu,hd]
  intro u hu v hv' huv
  rw [light_difference]
  exact m.extent (restrict r.toRay hu hv' huv)
    (ht.trans (r.mono (left_mem_Icc.mpr r.order) hu hu.1)) (hv u hu)

theorem Trip.encounter (h : Verified a j δ) (p : present a j b) :
    ∃! q : ℝ × ℝ, q ∈ (fun i => (T i,θ i)) '' Icc s t ∧ cut b (sight a.o q.1 q.2) := by
  have w := r.walk m
  have hn : Sweep a j δ := ⟨h,⟨C,m.controlled⟩,m.small⟩
  obtain ⟨i,hi,he⟩ := w.crosses hn p
  refine ⟨_,⟨mem_image_of_mem _ (Ioo_subset_Icc_self hi),he⟩,?_⟩
  rintro q ⟨⟨k,hk,rfl⟩,hb⟩
  exact Prod.ext (w.one hn p hk (Ioo_subset_Icc_self hi) hb he).1
    (w.one hn p hk (Ioo_subset_Icc_self hi) hb he).2

theorem Trip.exact (h : Verified a j δ) (p : present a j b)
    (ht : StrictMonoOn T (Icc s t)) : ∃! i, i ∈ Icc s t ∧ cut b (sight a.o (T i) (θ i)) := by
  have w := r.walk m
  have hn : Sweep a j δ := ⟨h,⟨C,m.controlled⟩,m.small⟩
  obtain ⟨i,hi,he⟩ := w.crosses hn p
  have hu := Ioo_subset_Icc_self hi
  exact ⟨i,⟨hu,he⟩,fun k hk => ht.injOn hk.1 hu (w.one hn p hk.1 hu hk.2 he).1⟩

end
end Tidal.Sheets
