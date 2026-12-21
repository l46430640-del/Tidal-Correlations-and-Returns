import Tidal.Belt.Events

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

open Generic Particle.Sky
variable {o : Orbit} {d A x : ℝ} {b : Letter.Logbook A C x} {m : Mark} {p : Plane}

def launched (o : Orbit) (m : Mark) (p : Plane) :=
  m.m ≠ 0 ∨ m.k ≠ 0 ∨ Liouville.endpoint o m p 1 ≠ 0

theorem shifted (e : Later o a.o d) (ha : Controlled a C) (hm : launched o m p) :
    ∃ c, moving a.o c (Particle.path o m p d 0)
      (Particle.velocity o m (Particle.path o m p) d) := by
  let c := m.c+2*a.o.h a.o.a
  have he : Particle.mark a.o c m.m m.k = m := by simp [Particle.mark,c]
  have hx := e.endpoint_shift (m := m) ha.tail p
  have hf := moving_of e.start c m.m m.k (Particle.path o m p d)
  rw [he,hx,e.frame m le_rfl,zero_add] at hf
  exact ⟨c,hf.mpr hm⟩

theorem each (e : Later o a.o d) (ha : Controlled a C) (hm : launched o m p) (κ : ℝ) :
    let f := Particle.path o m p
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ radius a i κ →
      exactPower o (fun s => f s 0) (Particle.velocity o m f) κ (t+d) := by
  let f := Particle.path o m p
  let γ := fun s => f s 0
  let v := Particle.velocity o m f
  have hv : Geodesic a.o (Generic.shift d γ) (Generic.shift d v) :=
    e.geodesic (flies e.zero m p).projects
  obtain ⟨c,hc⟩ := shifted e ha hm
  have hf : moving a.o c (Generic.shift d γ 0) (Generic.shift d v 0) := by
    simpa only [Generic.shift,zero_add] using hc
  filter_upwards [power ha hv hf κ] with i hi t ht hs
  have hu := e.start.ge.trans (active ht)
  have he : a.o.T t = o.T (t+d) := congrFun (e.translate hu) 0
  have hh := hi t ht hs
  rwa [he,e.matrix hu] at hh

/-- One sequence of sweeps for all launches, even those with a
limiting pole or a vanishing transverse momentum. -/
theorem simultaneous (h : Survey o C) (L κ : ℝ) :
    ∃ d ≥ L, ∃ a : Train, Later o a.o d ∧ Controlled a C ∧
      ∀ m p, launched o m p →
        let f := Particle.path o m p
        ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ radius a i κ →
          exactPower o (fun s => f s 0) (Particle.velocity o m f) κ (t+d) := by
  obtain ⟨d,_,_,_,a,hd,_,g⟩ := checkpoint h.returns one_pos L
  have e := g.later h.zero rfl
  exact ⟨d,hd,a,e,g.control,fun _ _ hm => each e g.control hm κ⟩

end
end Tidal.Belt
