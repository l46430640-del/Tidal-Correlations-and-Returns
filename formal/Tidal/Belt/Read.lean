import Tidal.Belt.Light
import Tidal.Belt.Invariant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

variable {ι : Type} {j : ι → ℕ} {τ : ι → ℝ} {l : Filter ι} {w : Ultrafilter ι}

theorem negligible {s : Scale ι} (e : Epoch s (fun _ => a) j C) :
    Read s (fun i => drift a (j i)) 0 := by
  obtain ⟨_,hu⟩ := e.next.time
  have hb := tiny one_pos (f := fun i => a.T (j i)) (s := s)
    (e.height.mono fun _ hi => by rwa [one_mul])
  simpa only [mul_zero] using! (hu.abs.pow 3).mul hb

theorem observation (ht : Tendsto (current (fun _ => a) j) w atTop)
    (hw : ∀ᶠ i in w, Central a (j i) (τ i) C) (p : ℝ → Particle.Sky.Plane) :
    ∃ x : Core (fine ht).K, ∃ h z n, Anchor (fine ht) (fun _ => a) j x ∧
      Sample (fine ht) (fun i => sampleAt a p (τ i)) n x.H 0 x.P h z ∧
      Local (fine ht) a.o τ x.H := by
  let s := fine ht
  have e : Epoch s (fun _ => a) j C := fine_epoch (hw.mono fun _ hi => hi.toControlled) ht
  have ha : ∀ᶠ i in s.u, a.o.a ≤ τ i := hw.mono fun _ hi => active hi.arc
  obtain ⟨x,m⟩ := e.base
  have hH := m.H.adjust (negligible e) (hw.mono fun _ hi => hi.frozen.2)
  have hP := m.P.adjust (negligible e) (hw.mono fun _ hi => hi.frozen.1)
  have r : Local s a.o τ x.H := ⟨hw.mono fun _ hi => hi.start,hH,m.sweep.pos⟩
  obtain ⟨_,hJ,hC,hφ⟩ := r.wall r.initial
  obtain ⟨n,D,hn,hD⟩ := bounded_twist (t := τ) e.control ha
  obtain ⟨h,z,hh,hz,_⟩ := angles s (fun _ => a) τ (fun i => p (τ i) 0)
  have hz' := (hD.pow 2).eq hφ (ha.mono fun _ hi => sq_sqrt (a.o.φpos hi).le)
  rw [sq_eq_zero_iff.mp hz'] at hD
  exact ⟨x,h,z,n,m,⟨ha.mono fun _ hi => pose_valid hi _,hn,hH,hD,hP,hJ,hC,hh,hz⟩,r⟩

theorem equality (ht : Tendsto (current (fun _ => a) j) w atTop)
    (hw : ∀ᶠ i in w, Central a (j i) (τ i) C)
    (hv : Geodesic a.o γ v) (hm : moving a.o c (γ 0) (v 0)) (κ : ℝ) :
    Read (fine ht) (fun i => exp (4*(a.o.T (τ i)+κ)+(fine ht).height i)*
      (balance (matrix a.o γ v (τ i))-1)) 0 := by
  let p := Particle.reduce a.o γ v
  obtain ⟨_,_,_,_,h,m,r⟩ := observation ht hw p
  have hs := Sundial.simple h.sweep m.unit_sq h.threshold
  obtain ⟨_,hi⟩ := hw.exists
  obtain ⟨_,hf⟩ := (represent hi.tail hv hm).boost r r.initial
  have hl : ∀ᶠ i in (fine ht).u, 0 < lapse a.o (τ i) (p (τ i) 0) :=
    hw.mono fun _ h => lapse_pos (active h.arc) _
  have hq := suppression (represent hi.tail hv hm) r κ
  have hp : Read (fine ht) (fun i => exp (4*(a.o.T (τ i)+κ)+(fine ht).height i)*
      (balance (imageAt a (momentum a.o c γ v) p (τ i))-1)) 0 := by
    rcases identify m h.sweep with hn|hn
    · exact physical_gap m hf hl (axes m h.sweep hn h.sweep.sum) hs.xy hq
    exact physical_gap m hf hl (axes m h.sweep hn ((add_comm ..).trans h.sweep.sum)) hs.xz hq
  refine hp.congr ?_
  filter_upwards [hw] with i hi
  rw [← image_eq hv c (hv.zero.ge.trans (active hi.arc))]
  rfl

end
end Tidal.Belt
