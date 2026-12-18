import Tidal.Areal.Projection

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical ENNReal

/-! The ordinary area-time evolution preserves ds dp dn d(log phi)
between any two regular area sections. -/

open Tidal.Generic

def reached (A B : ℝ) := valid A (initial B) ∩ {v | 0 < v 2}

def advance (A B : ℝ) := Function.invFunOn (source A (initial B)) (reached A B)

variable {A B : ℝ} {u v : Screen} {S : Set Screen}

theorem open_reached (A B : ℝ) : IsOpen (reached A B) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hn : 0 < v 2 := hv.2
  exact inter_mem ((init_deriv (A := B) hn).continuousAt.preimage_mem_nhds
    ((open_accessible A).mem_nhds hv.1))
    ((isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hn)

def connects (A B : ℝ) (u v : Screen) :=
  0 < v 2 ∧ returned A (initial B) v u

theorem connect_iff :
    connects A B u v ↔ v ∈ reached A B ∧ source A (initial B) v = u := by
  rw [connects,returned_iff]
  exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩

theorem connection (h : connects A B u v) : advance A B u = v := by
  obtain ⟨hv,rfl⟩ := connect_iff.mp h
  exact (no_repetition B).leftInvOn_invFunOn hv

theorem exists_time (hab : A < B) (hx : Active (initial A u)) :
    ∃ t > 0, flow t (initial A u) 0 = B := by
  let x := initial A u
  obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((Selection.diverge hx).eventually (eventually_ge_atTop B))).exists
  have hc : ContinuousOn (fun s => flow s x 0) (Icc 0 t) :=
    fun _ hs => (hasDerivAt_pi.mp (dflow x hs.1) 0).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hc (show B ∈ Icc _ _ from
    ⟨by rw [flow_zero]; exact hab.le,hb⟩)
  refine ⟨s,hs.1.lt_of_ne ?_,he⟩
  rintro rfl
  simp only [flow_zero] at he
  exact hab.ne he

def atTime (y : State) : Screen := ![y 1,y 2,exp (y 3),y 4]

theorem landing {t : ℝ} (ht : 0 < t) (hu : 0 < u 2)
    (he : flow t (initial A u) 0 = B) :
    connects A B u (atTime (flow t (initial A u))) := by
  refine ⟨exp_pos _,hu,t,ht,?_⟩
  ext i
  fin_cases i
  · exact he
  · rfl
  · rfl
  · simp [initial,atTime]
  rfl

theorem reaches (hab : A < B) (hu : 0 < u 2) (hx : Active (initial A u)) :
    connects A B u (advance A B u) := by
  obtain ⟨t,ht,he⟩ := exists_time hab hx
  have h := landing ht hu he
  rwa [connection h]

theorem forward (h : connects A B u v) :
    ∃ J : Block, HasStrictFDerivAt (advance A B) J u ∧ J.det = 1 := by
  obtain ⟨hv,rfl⟩ := connect_iff.mp h
  obtain ⟨D,hd,he⟩ := area_jacobian hv.1 hv.2
  obtain ⟨g,J,hg,hj,_,h0,hf⟩ := inverse hd he
  refine ⟨J,hg.congr_of_eventuallyEq ?_,hj⟩
  filter_upwards [hf,hg.continuousAt
    ((open_reached A B).mem_nhds (h0.symm ▸ hv))] with w hw hh
  exact (connection (connect_iff.mpr ⟨hh,hw⟩)).symm

theorem volume_law (hS : MeasurableSet S) (h : ∀ u ∈ S, ∃ v, connects A B u v) :
    volume (advance A B '' S) = volume S := by
  have hall (u) (hu : u ∈ S) : connects A B u (advance A B u) := by
    obtain ⟨_,hv⟩ := h _ hu
    rwa [connection hv]
  have hi : InjOn (advance A B) S :=
    (show LeftInvOn (source A (initial B)) (advance A B) S from
      fun u hu => (connect_iff.mp (hall u hu)).2).injOn
  have hd (u) (hu : u ∈ S) :
      HasFDerivAt (advance A B) (fderiv ℝ (advance A B) u) u ∧
      (fderiv ℝ (advance A B) u).det = 1 := by
    obtain ⟨D,hd,he⟩ := forward (hall u hu)
    rw [hd.hasFDerivAt.fderiv]
    exact ⟨hd.hasFDerivAt,he⟩
  have ht := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f' := fderiv ℝ (advance A B)) (fun u hu => (hd u hu).1.hasFDerivWithinAt) hi (fun _ => 1)
  have he := setLIntegral_congr_fun (μ := volume) hS (f := fun u =>
    ENNReal.ofReal |(fderiv ℝ (advance A B) u).det| * 1) (g := fun _ => (1:ℝ≥0∞))
    (fun u hu => by simp [(hd u hu).2])
  rw [he] at ht
  simpa using ht

theorem preserves (hab : A < B) (hS : MeasurableSet S)
    (h : ∀ u ∈ S, 0 < u 2 ∧ Active (initial A u)) :
    volume (advance A B '' S) = volume S :=
  volume_law hS fun _ hu => ⟨_,reaches hab (h _ hu).1 (h _ hu).2⟩

end
end Tidal.Areal
