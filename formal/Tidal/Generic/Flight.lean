import Tidal.Generic.Time

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {s : ℝ} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t C : ℝ} {p : Plane} {m : Mark}
open Liouville

/-! Pull the conclusions at late zeros back to particles launched
on the specified regular slice, at fixed Killing momenta. -/

namespace Later
variable (h : Later o w t)
include h

theorem flight {f : ℝ → Plane} (hf : Flight o m f) : Flight w m (shift t f) := by
  refine ⟨h.start,fun s hs => ?_⟩
  rw [h.sky hs]
  exact (hf.law _ (add_nonneg hs h.time)).comp_add_const s t

theorem frame (m : Mark) (hs : 0 ≤ s) (u ρ : ℝ) :
    frameAt w m s u ρ = frameAt o m (s+t) u ρ := by
  have hs' := h.sky hs
  have hr := h.area hs
  have he : w.s s = o.s (s+t) := congrArg Sky.s hs'
  have hf : w.φ s = o.φ (s+t) := congrArg Sky.φ hs'
  rw [frameAt,frameAt,hs']
  simp only [Frame.base,Frame.U,Frame.V,hr,he,hf]

theorem lift (ht : Data.Tail w C) (m : Mark) (p : Plane) :
    Tendsto (Particle.path o m p) atTop (𝓝 (endpoint o m p)) ∧
      Arrives w m (shift t (Particle.path o m p)) (endpoint o m p) := by
  obtain ⟨q,hq⟩ := arrives ht (h.flight (flies h.zero m p))
  have he := unshift hq.tends
  rw [endpoint,he.limUnder_eq]
  exact ⟨he,hq⟩

theorem extreme (ht : Data.Tail w C) (hn : endpoint o m p 1 ≠ 0) :
    Fast (velocity o m (Particle.path o m p)) := by
  obtain ⟨_,hq⟩ := h.lift ht m p
  obtain ⟨h1,h2,h3,h4⟩ := hq.fast ht hn
  let v := velocity o m (Particle.path o m p)
  let u := velocity w m (shift t (Particle.path o m p))
  have he : ∀ᶠ s in atTop, u s = v (s+t) :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ hs => h.frame _ hs _ _
  have hb : ∀ r : ℝ, Tendsto (fun s => (u s).b/(u s).G) atTop (𝓝 r) →
      Tendsto (fun s => (v s).b/(v s).G) atTop (𝓝 r) :=
    fun _ hb => unshift (t := t) (hb.congr' (he.mono fun _ eq =>
      congrArg (fun a : Velocity => a.b/a.G) eq))
  refine ⟨unshift (t := t) (h1.congr' (he.mono fun _ eq => congrArg Velocity.G eq)),
    unshift (t := t) (h2.congr' (he.mono fun _ eq => congrArg (fun a : Velocity => a.x/a.G) eq)),
    unshift (t := t) (h3.congr' (he.mono fun _ eq => congrArg (fun a : Velocity => a.y/a.G) eq)),
    h4.imp (hb _) (hb _)⟩

theorem endpoint_shift (ht : Data.Tail w C) (p : Plane) :
    Liouville.endpoint w m (Particle.path o m p t) = Liouville.endpoint o m p := by
  apply Tendsto.limUnder_eq
  refine (h.lift ht m p).2.tends.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simpa only [shift,zero_add] using (h.flight (flies h.zero m p)).eq hs

theorem moving (ht : Data.Tail w C) (hn : endpoint o m p 1 ≠ 0) :
    ∃ c, Instant.moving w c (Particle.path o m p t 0)
      (velocity o m (Particle.path o m p) t) := by
  let c := m.c+2*w.h w.a
  have he : Particle.mark w c m.m m.k = m := by simp [Particle.mark,c]
  have hx := h.endpoint_shift (m := m) ht p
  have hm := (Instant.moving_of h.start c m.m m.k (Particle.path o m p t))
  rw [he,hx,h.frame m le_rfl,zero_add] at hm
  exact ⟨c,hm.mpr (.inr (.inr hn))⟩

end Later

theorem passengers (h0 : o.a = 0) (hr : Recurs (chart o 0) C) (m : Mark) :
    ∀ᵐ p ∂volume, sin (endpoint o m p 0) ≠ 0 ∧ endpoint o m p 1 ≠ 0 ∧
      Tendsto (Particle.path o m p) atTop (𝓝 (endpoint o m p)) ∧
      Fast (velocity o m (Particle.path o m p)) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := checkpoint hr one_pos 0
  have hi := h.later h0 rfl
  have ht (p) := (hi.lift h.control.tail m p).1
  have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hs : ∀ᵐ y : ℝ ∂volume, sin y ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ ((countable_range (fun n : ℤ => n*π)).measure_zero volume)
    intro y hy
    exact sin_eq_zero_iff.mp (not_not.mp hy)
  have he : ∀ p, Tendsto (fun s => sheet m (chart o 0) s p) atTop (𝓝 (endpoint o m p)) := ht
  filter_upwards [limit_ae m _ he 0 hs,limit_ae m _ he 1 hz] with p hp hn
  exact ⟨hp,hn,ht p,hi.extreme h.control.tail hn⟩

end
end Tidal.Generic
