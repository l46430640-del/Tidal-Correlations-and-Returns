import Tidal.Pulse.Readout

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {x : Core s.K} {t θ : ι → ℝ}

def atPoint (a : ι → Train) (t θ : ι → ℝ) (i : ι) := pose (a i).o (t i) (θ i)

theorem weak {o : Orbit} {u : ℝ} (ht : Tail o C) (hu : o.a ≤ u) :
    |o.n u| ≤ 1 ∧ |√(o.φ u)| ≤ 1 ∧ |o.h u| ≤ 1 ∧ |o.p u| ≤ 1 ∧ |o.j u| ≤ 1 := by
  have hh := ht.energy _ hu
  rw [abs_of_pos (o.npos hu),abs_of_nonneg (sqrt_nonneg _),abs_of_pos (o.hpos hu)]
  refine ⟨(o.n_lt hu).le.trans hh,?_,hh,(o.p_lt hu).le.trans hh,(o.j_lt hu).le.trans hh⟩
  apply le_trans _ hh
  have he := o.constraint hu
  unfold Orbit.e at he
  exact sqrt_le_iff.mpr ⟨(o.hpos hu).le,by
    linarith only [he,sq_nonneg (o.p u),sq_nonneg (o.j u),sq_nonneg (o.h u-2*o.n u)]⟩

theorem bounded_twist (e : ∀ᶠ i in s.u, Controlled (a i) C)
    (ht : ∀ᶠ i in s.u, (a i).o.a ≤ t i) :
    ∃ n D, Read s (fun i => (a i).o.n (t i)) n ∧ Read s (fun i => √((a i).o.φ (t i))) D := by
  have bounds := (e.and ht).mono fun _ h => weak h.1.tail h.2
  obtain ⟨n,hn⟩ := of_bound s (bounds.mono fun _ h => h.1)
  obtain ⟨D,hD⟩ := of_bound s (bounds.mono fun _ h => h.2.1)
  exact ⟨n,D,hn,hD⟩

theorem central (e : Prior s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i))
    (hs : ∀ᶠ i in s.u, |(a i).o.s (t i)| ≤ (a i).T (j i-1)/4)
    {h z : s.K} (hh : Read s (fun i => (atPoint a t θ i).h) h)
    (hz : Read s (fun i => (atPoint a t θ i).ζ) z) :
    ∃ n D, Sample s (atPoint a t θ) n x.H D x.P h z := by
  obtain ⟨n,D,hn,hD⟩ := bounded_twist e.control (ht.mono fun _ hi => active hi)
  have hb := ((ht.and hs).and e.control).mono fun _ hi => freeze hi.2.tail hi.1.1 hi.1.2
  have hw := (ht.and hs).mono fun _ hi => wall_short hi.1 hi.2
  have hx := tiny (s := s) (f := fun i => (a i).T (j i-1)/2) (by norm_num : (0:ℝ)<1/2)
    (e.height.mono fun _ hi => by linarith only [hi])
  refine ⟨n,D,ht.mono fun _ hi => pose_valid (active hi) _,hn,
    m.H.adjust (fast e) (hb.mono fun _ hi => hi.2),hD,m.P.adjust (fast e) (hb.mono fun _ hi => hi.1),
    squeezed hx (hw.mono fun _ hi => hi.1.trans hi.2),?_,hh,hz⟩
  exact squeezed hx (hw.mono fun _ hi => (abs_of_nonneg ((abs_nonneg _).trans hi.1)).le.trans hi.2)

theorem angles (s : Scale ι) (a : ι → Train) (t θ : ι → ℝ) :
    ∃ h z, Read s (fun i => (atPoint a t θ i).h) h ∧
      Read s (fun i => (atPoint a t θ i).ζ) z ∧ h^2+z^2 = 1 := by
  obtain ⟨h,hh⟩ := of_bound s (f := fun i => (atPoint a t θ i).h) (a := 1)
    (.of_forall fun _ => tilt_le ..)
  obtain ⟨z,hz⟩ := of_bound s (f := fun i => (atPoint a t θ i).ζ) (a := 1)
    (.of_forall fun _ => spin_le ..)
  exact ⟨h,z,hh,hz,((hh.pow 2).add (hz.pow 2)).eq (Read.one s) (.of_forall fun _ => angle_unit ..)⟩

end
end Tidal.Pulse
