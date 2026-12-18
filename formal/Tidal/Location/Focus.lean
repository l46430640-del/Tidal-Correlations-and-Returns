import Tidal.Location.Window

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ : ℝ}
variable {t θ : ι → ℝ} {l : Filter ι}

theorem Epoch.top (e : Epoch s a j C) : Tendsto (current a j) s.u atTop :=
  tendsto_atTop_mono' _ e.height s.top

theorem window_wall (C : ℝ) {b : ℝ} (hb : b < 1) :
    ∀ᶠ T : ℝ in atTop, log T^2+128*C*log T^5-T ≤ -(b*T) := by
  have h1 : 0 < 1-b := sub_pos.mpr hb
  filter_upwards [Selection.log_dominated 2 (2/(1-b)),Selection.log_dominated 5 (256*C/(1-b))]
    with T hx hy
  rw [div_mul_eq_mul_div,div_le_iff₀ h1] at hx hy
  linarith only [hx,hy]

theorem window_bounds (e : Epoch s a j C) (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C) :
    Read s (fun i => (a i).o.j (t i)) 0 ∧ Read s (fun i => upperWall (a i).o (t i)) 0 := by
  have hr := tiny (s := s) (f := fun i => current a j i/2) (by norm_num : (0:ℝ)<1/2)
    (e.height.mono fun i hi => by unfold current; linarith only [hi])
  have hu : ∀ᶠ i in s.u, |(a i).o.j (t i)| ≤ upperWall (a i).o (t i) ∧
      upperWall (a i).o (t i) ≤ exp (-(current a j i/2)) := by
    filter_upwards [hw,e.top.eventually (window_wall C (by norm_num : (1:ℝ)/2 < 1))]
      with i hi hh
    obtain ⟨hx,hy⟩ := wall _ (active hi.arc)
    refine ⟨hx,hy.trans (exp_le_exp.mpr ?_)⟩
    unfold current at *
    linarith only [hh,hi.close,(abs_le.mp hi.area).1]
  exact ⟨squeezed hr (hu.mono fun _ hi => hi.1.trans hi.2),
    squeezed hr (hu.mono fun _ hi => (abs_of_nonneg ((abs_nonneg _).trans hi.1)).le.trans hi.2)⟩

theorem window_change (e : Epoch s a j C) (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    {f g : ι → ℝ → ℝ}
    (hd : ∀ i u, Window (a i) (j i) u C → HasDerivAt (f i) (g i u) u)
    (hg : ∀ u : ι → ℝ, (∀ᶠ i in s.u, u i ∈ uIcc ((a i).z (j i)) (t i)) →
      (∀ᶠ i in s.u, Window (a i) (j i) (u i) C) →
      Read s (fun i => g i (u i)) 0) :
    Read s (fun i => f i (t i)-f i ((a i).z (j i))) 0 := by
  have hh : ∀ i, Window (a i) (j i) (t i) C → ∃ u ∈ uIcc ((a i).z (j i)) (t i),
      f i (t i)-f i ((a i).z (j i)) = (t i-(a i).z (j i))*g i u := by
    intro i hi
    obtain ⟨u,hu,he⟩ := mean (t := (a i).z (j i)) (u := t i)
      (fun v hv => hd i v (hi.segment hv))
    exact ⟨u,hu,he⟩
  choose! u hu using hh
  obtain ⟨_,hr⟩ := e.next.time
  obtain ⟨_,ht⟩ := bounded (hr.pow 3) (hw.mono fun _ hi =>
    duration hi.tail (arc_slot (contains _ _)) (arc_slot hi.arc))
  have hseg := hw.mono fun i hi => (hu i hi).1
  have hl := ht.mul (hg u hseg ((hw.and hseg).mono fun _ hi => hi.1.segment hi.2))
  rw [mul_zero] at hl
  exact hl.congr (hw.mono fun i hi => (hu i hi).2.symm)

theorem central_window (e : Epoch s a j C) {x : Core s.K} (m : Anchor s a j x)
    (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C) (θ : ι → ℝ) :
    ∃ h z n D, View s a j x t θ h z ∧ Sample s (atPoint a t θ) n x.H D x.P h z := by
  have ht := hw.mono fun _ hi => hi.arc
  obtain ⟨n,D,hn,hD⟩ := bounded_twist e.control (ht.mono fun _ hi => active hi)
  obtain ⟨h,z,hh,hz,hv⟩ := angles s a t θ
  obtain ⟨hJ,hC⟩ := window_bounds e hw
  have h₁ := window_change e hw (f := fun i => (a i).o.h)
    (g := fun i u => -(a i).o.j u^2/2) (fun i _ hi => (a i).o.dh (active hi.arc)) (by
      intro u _ hu
      simpa using (((window_bounds e hu).1.pow 2).neg.half))
  have h₂ := window_change e hw (f := fun i => (a i).o.p)
    (g := fun i u => -(a i).o.j u*upperWall (a i).o u) (by
      intro i u hi
      convert! ((a i).o.flow u (active hi.arc)).hp using 1
      unfold Orbit.j upperWall
      ring) (by
        intro u _ hu
        obtain ⟨ha,hb⟩ := window_bounds e hu
        simpa using ha.neg.mul hb)
  have p : Sample s (atPoint a t θ) n x.H D x.P h z :=
    ⟨ht.mono fun _ hi => pose_valid (active hi) _,hn,by
      simpa only [zero_add,sub_add_cancel,Train.H] using! h₁.add m.H,hD,by
      simpa only [zero_add,sub_add_cancel] using! h₂.add m.P,hJ,hC,hh,hz⟩
  exact ⟨h,z,n,D,⟨m,ht,hh,hz,hv,(p.invariant_read m.sweep).2,fun _ => ⟨n,D,p⟩,
    p.event_inside m.sweep m.threshold⟩,p⟩

theorem focus (e : Epoch s a j C) {x : Core s.K} (m : Anchor s a j x)
    (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C) (θ : ι → ℝ) :
    ∃ h z, View s a j x t θ h z := by
  obtain ⟨h,z,_,_,p,_⟩ := central_window e m hw θ
  exact ⟨h,z,p⟩

end
end Tidal.Pulse
