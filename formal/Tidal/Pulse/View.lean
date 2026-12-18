import Tidal.Pulse.Drift

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! On a whole sweep either the central approximation holds or the
index has real part strictly inside the Kasner interval. We do not
assign overlap points in advance. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ : ι → ℝ} {x : Core s.K} {h z : s.K} {δ : ℝ}

structure View {ι : Type} (s : Scale ι) (a : ι → Train) (j : ι → ℕ)
    (x : Core s.K) (t θ : ι → ℝ) (h z : s.K) : Prop extends Anchor s a j x where
  location : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i)
  re : Read s (fun i => (atPoint a t θ i).h) h
  im : Read s (fun i => (atPoint a t θ i).ζ) z
  unit : h^2+z^2 = 1
  regular : ∀ᶠ i in s.u, quad (data (atPoint a t θ i)) ≠ 0
  near : z ≠ 0 → ∃ n D, Sample s (atPoint a t θ) n x.H D x.P h z
  nonzero : (∀ᶠ i in s.u, event (atPoint a t θ i)) → z ≠ 0

theorem view_with_edges (e : Prior s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i)) (hp : 0 < δ)
    (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∃ h z, View s a j x t θ h z ∧
      (z = 0 → ∀ᶠ i in s.u, (S (atPoint a t θ i)).re ∈ Ioo 0 1) := by
  obtain ⟨h,z,hh,hz,hv⟩ := angles s a t θ
  rcases s.u.em (fun i => |(a i).o.s (t i)| ≤ (a i).T (j i-1)/4) with hs|hs
  · obtain ⟨n,D,p⟩ := central e m ht hs hh hz
    refine ⟨h,z,⟨m,ht,hh,hz,hv,(p.invariant_read m.sweep).2,fun _ => ⟨n,D,p⟩,
      p.event_inside m.sweep m.threshold⟩,fun h₀ => ?_⟩
    obtain ⟨hl,hr⟩ := m.sweep.border p.unit_sq m.threshold h₀
    have hu := (p.invariant_read m.sweep).1.re
    exact (hu.positive hl).and (hu.lt (Read.one s) hr)
  have he := tiny (s := s) (f := fun i => |(a i).o.s (t i)|) (by norm_num : (0:ℝ)<1/4)
    ((e.height.and hs).mono fun _ hi => by linarith only [hi.1,not_le.mp hi.2])
  have hl : ∃ k, Epoch s a k C ∧ ∀ᶠ i in s.u, t i ∈ leg (a i) (k i) := by
    rcases s.u.em (fun i => t i ∈ leg (a i) (j i)) with hu|hu
    · exact ⟨j,now e,hu⟩
    exact ⟨_,e,(ht.and hu).mono fun _ hi => (legs hi.1).resolve_right hi.2⟩
  obtain ⟨k,ek,hk⟩ := hl
  obtain ⟨d,hd,_⟩ := read_dir s a k
  obtain ⟨rfl,rfl⟩ := compressed hd hk hp ha he hh hz
  obtain ⟨w,hw⟩ := ek.base
  have hb := (far ek hw hk hd hh hz).2
  refine ⟨h,0,⟨m,ht,hh,hz,hv,hb.mono fun _ hi => hi.1,fun ha => (ha rfl).elim,?_⟩,
    fun _ => hb.mono fun _ hi => hi.2⟩
  intro hu
  obtain ⟨_,hi,_,hl,hr⟩ := (hu.and hb).exists
  exact (hi.elim (fun h => h.2.not_ge hl.le) (fun h => h.2.not_ge hr.le)).elim

theorem view (e : Prior s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i)) (hp : 0 < δ)
    (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∃ h z, View s a j x t θ h z := by
  obtain ⟨h,z,p,_⟩ := view_with_edges e m ht hp ha
  exact ⟨h,z,p⟩

theorem View.event {v : ι → ℝ} (p : View s a j x t θ h z) (hv : ∀ᶠ i in s.u, |v i| ≤ 1)
    (hz : z ≠ 0) (hs : ∀ᶠ i in s.u, (S (atPoint a t θ i)).im = 0) :
    let r := atPoint a t θ
    (x.y h = x.first ∧ Read s (fun i => (S (r i)).re) (Pencil.hit (x.q^2)) ∧
      ∀ᶠ i in s.u, passage (r i) ∧ 0 < slope (r i) (v i)) ∨
    (x.y h = x.last ∧ x.q < 2 ∧ Read s (fun i => (S (r i)).re) (Pencil.era (x.q^2)) ∧
      ∀ᶠ i in s.u, finish (r i) ∧ slope (r i) (v i) < 0) := by
  obtain ⟨_,_,r⟩ := p.near hz
  exact r.classify p.sweep hv p.threshold hz hs

theorem View.read_signal (p : View s a j x t θ h z) (hz : z ≠ 0) :
    ∃ c > 0, Read s (fun i => signal (atPoint a t θ i))
      (c*(x.y h-x.first)*(x.last-x.y h)) := by
  obtain ⟨_,_,r⟩ := p.near hz
  exact r.read_signal p.sweep hz

end
end Tidal.Pulse
