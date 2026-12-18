import Tidal.Pulse.Edge

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ : ι → ℝ} {x : Core s.K} {n H D P L d : s.K}

theorem retained (e : Epoch s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ leg (a i) (j i))
    (hd : Read s (fun i => dir (a i) (j i)) d)
    (f : Far s (atPoint a t θ) n H D P L d) :
    2*H-d*P = 2*x.H-|x.P| ∧ transported H (d*P) L n = 2*(x.H-|x.P|)*|x.P|^2 := by
  have hb := (e.control.and ht).mono fun _ hi => carry_bound hi.1.late hi.2
  have hg := f.rH.sub (hd.mul f.rP).half
  have h0 := m.H.sub m.P.abs.half
  have he : H-d*P/2 = x.H-|x.P|/2 := by
    apply hg.only
    apply h0.adjust e.error
    filter_upwards [hb] with i hi
    simpa only [flowG,(orientation (a i) (j i)).2.1] using! hi.1
  refine ⟨by linear_combination 2*he,?_⟩
  have hI : Read s (fun i => flowI (a i).o (dir (a i) (j i)) (t i))
      (transported H (d*P) L n) :=
    (((Read.two s).mul (f.rH.sub (hd.mul f.rP))).mul (((hd.mul f.rP).pow 2).add
      (f.rJ.pow 2))).sub (((Read.two s).mul f.rn).mul (f.rJ.pow 2))
  have hV : Read s (fun i => flowI (a i).o (dir (a i) (j i)) ((a i).z (j i)))
      (2*(x.H-|x.P|)*|x.P|^2) := by
    apply (((Read.two s).mul (m.H.sub m.P.abs)).mul (m.P.abs.pow 2)).congr
    exact .of_forall fun i => by
      simp [flowI,transported,Orbit.j,((a i).chain (j i)).left,(orientation (a i) (j i)).2.1,Train.v,Train.H]
  obtain ⟨_,hi,_,hii⟩ := hI.sqrt (ht.mono fun _ hi => flowI_nonneg hi)
  obtain ⟨_,hv,_,hvv⟩ := hV.sqrt (.of_forall fun i => flowI_nonneg
    (show (a i).z (j i) ∈ leg (a i) (j i) from left_mem_Icc.mpr ((a i).chain _).ordered.le))
  have hsmall := (Read.ofNat s 6).mul e.error
  rw [mul_zero] at hsmall
  rw [← hii,← hvv,hi.only (hv.adjust hsmall (hb.mono fun _ hi => hi.2))]

theorem model_far (e : Epoch s a j C)
    (ht : ∀ᶠ i in s.u, t i ∈ leg (a i) (j i))
    (hd : Read s (fun i => dir (a i) (j i)) d)
    (hh : Read s (fun i => (atPoint a t θ i).h) d)
    (hz : Read s (fun i => (atPoint a t θ i).ζ) 0) :
    ∃ n H D P L, Far s (atPoint a t θ) n H D P L d := by
  have hh' := ht.mono fun i hi => ((a i).starts _).trans hi.1
  obtain ⟨n,D,hn,hD⟩ := bounded_twist e.control hh'
  have hw := (e.control.and hh').mono fun _ h => weak h.1.tail h.2
  obtain ⟨H,hH⟩ := of_bound s (hw.mono fun _ hi => hi.2.2.1)
  obtain ⟨P,hP⟩ := of_bound s (hw.mono fun _ hi => hi.2.2.2.1)
  obtain ⟨L,hL⟩ := of_bound s (hw.mono fun _ hi => hi.2.2.2.2)
  refine ⟨n,H,D,P,L,hh'.mono fun _ hi => pose_valid hi _,hn,hH,hD,hP,hL,?_,hh,hz⟩
  have hr := tiny (s := s) (f := fun i => (a i).o.T (t i)) one_pos (by
    filter_upwards [ht,e.height] with i hi he
    rw [one_mul]
    exact he.trans ((a i).o.T_le ((a i).starts _) hi.1))
  apply (hd.mul hL).adjust hr
  filter_upwards [ht,hh'] with i hi hp
  change |upperWall (a i).o (t i)-dir (a i) (j i)*(a i).o.j (t i)| ≤ _
  rw [axis hi,(a i).o.area_eq hp,abs_of_pos (mul_pos ((a i).o.rpos hp) (exp_pos _))]
  exact mul_le_of_le_one_right ((a i).o.rpos hp).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))

theorem far (e : Epoch s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ leg (a i) (j i))
    (hd : Read s (fun i => dir (a i) (j i)) d)
    (hh : Read s (fun i => (atPoint a t θ i).h) d)
    (hz : Read s (fun i => (atPoint a t θ i).ζ) 0) :
    CRead s (fun i => S (atPoint a t θ i)) (cx (Tides.kasner x.r)) ∧
      ∀ᶠ i in s.u, quad (data (atPoint a t θ i)) ≠ 0 ∧
        0 < (S (atPoint a t θ i)).re ∧ (S (atPoint a t θ i)).re < 1 := by
  obtain ⟨n,H,D,P,L,f⟩ := model_far e ht hd hh hz
  obtain ⟨hg,hv⟩ := retained e m ht hd f
  exact f.speciality m.speed m.lower m.upper (fun h => m.branch ((eq_div_iff two_ne_zero).mpr ((mul_comm _ _).trans h))) m.law hg hv

end
end Tidal.Pulse
