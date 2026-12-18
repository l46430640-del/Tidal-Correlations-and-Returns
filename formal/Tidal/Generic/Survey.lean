import Tidal.Generic.Excerpt

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {s : ℝ} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t C : ℝ} {p : Plane} {m : Mark}

/-! A single null exception on each initial area slice. First
choose radial data, then the arc, and finally the observers. -/

def Witness (o : Orbit) (C L : ℝ) (θ : ℝ → ℝ) (v : ℝ → Velocity) :=
  ∃ A ≥ L, ∃ t ≥ max L 1, ∃ z, ∃ b : Logbook A C z, Excerpt o θ v t b

def RegularFlight (o : Orbit) (C : ℝ) (m : Mark) (p : Plane) :=
  let θ := fun s => Particle.path o m p s 0
  let v := velocity o m (Particle.path o m p)
  Liouville.Fast v ∧ ∀ L, ∃ A ≥ L, ∃ t ≥ max L 1, ∃ z, ∃ b : Logbook A C z,
    Excerpt o θ v t b ∧ ∃ c, Instant.moving b.a.o c (b.θ 0) b.start

structure Survey (o : Orbit) (C : ℝ) : Prop where
  zero : o.a = 0
  returns : Recurs (chart o 0) C

namespace Survey
variable (h : Survey o C)
include h

theorem simultaneous {δ : ℝ} (hd : 0 < δ) (L : ℝ) :
    ∃ A ≥ L, ∃ t ≥ max L 1, ∃ z, ∀ θ v, Geodesic o θ v → 2*δ ≤ |sin (θ t)| →
      ∃ b : Logbook A C z, Excerpt o θ v t b := by
  obtain ⟨t,u,σ,l,a,ht,hu,g⟩ := checkpoint h.returns hd L
  have hl := g.later h.zero rfl
  refine ⟨_,hu,t,max_le ht g.after,Selection.record u l,fun θ v hv hθ => ?_⟩
  obtain ⟨b,hb,he,hf⟩ := g.observe (hl.geodesic hv) (by rwa [zero_add])
  exact ⟨b,g.law,hb.symm ▸ hl,hv,he,hf⟩

theorem off_poles (hv : Geodesic o θ v) {δ : ℝ} (hd : 0 < δ)
    (hθ : ∀ᶠ s in atTop, δ ≤ |sin (θ s)|) (L : ℝ) : Witness o C L θ v := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 hθ
  obtain ⟨A,hA,t,ht,z,hh⟩ := h.simultaneous (half_pos hd) (max L s)
  have hp := (max_le_iff.mp ht).1
  exact ⟨A,(max_le_iff.mp hA).1,t,max_le ((max_le_iff.mp hp).1) (max_le_iff.mp ht).2,
    z,hh θ v hv (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hs t (max_le_iff.mp hp).2)⟩

theorem finite (hv : Geodesic o θ v) :
    Tendsto (proper o θ v) atTop (𝓝 (Duration.stop o θ v)) := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := checkpoint h.returns one_pos 0
  have he := (g.later h.zero rfl).stop g.control.tail hv
  rwa [Duration.stop,he.limUnder_eq]

theorem regular_flight (hn : sin (Liouville.endpoint o m p 0) ≠ 0)
    (hρ : Liouville.endpoint o m p 1 ≠ 0) : RegularFlight o C m p := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := checkpoint h.returns one_pos 0
  have hl := g.later h.zero rfl
  have ht := (hl.lift g.control.tail m p).1
  have hf := hl.extreme g.control.tail hρ
  have hi := (continuous_sin.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht 0)).abs
  have hh := half_lt_self (abs_pos.mpr hn)
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hi.eventually (lt_mem_nhds hh))
  refine ⟨hf,fun L => ?_⟩
  obtain ⟨t,u,σ,l,a,ht',hu,g⟩ := checkpoint h.returns
    (half_pos (half_pos (abs_pos.mpr hn))) (max L s)
  have hl := g.later h.zero rfl
  have hv := (flies h.zero m p).projects
  obtain ⟨b,hb,he,hv'⟩ := g.observe (hl.geodesic hv) (by
    rw [zero_add,mul_div_cancel₀ _ two_ne_zero]
    exact (hs t (max_le_iff.mp ht').2).le)
  refine ⟨_,(max_le_iff.mp hu).1,t,max_le (max_le_iff.mp ht').1 g.after,Selection.record u l,
    b,⟨g.law,hb.symm ▸ hl,hv,he,hv'⟩,?_⟩
  simp only [Logbook.start,hb,he,hv',zero_add]
  exact hl.moving g.control.tail hρ

theorem free_fall (m : Mark) : ∀ᵐ p ∂volume, RegularFlight o C m p :=
  (passengers h.zero h.returns m).mono fun _ hp => h.regular_flight hp.1 hp.2.1

end Survey

theorem radial (T : ℝ) : ∀ᵐ v ∂volume, 0 < v 2 →
    (∃ o : Orbit, o.a = 0 ∧ chart o 0 = initial T v) ∧
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ o : Orbit, o.a = 0 → chart o 0 = initial T v → Survey o C := by
  filter_upwards [recurrent T] with v hv hn
  obtain ⟨ha,C,hC,hr⟩ := hv hn
  exact ⟨exists_orbit ha,C,hC,fun _ h0 he => ⟨h0,he.symm ▸ hr⟩⟩

end
end Tidal.Generic
