import Tidal.Generic.Survey

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

open Particle Particle.Sky
variable {o w : Orbit} {s : ℝ} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t C : ℝ} {p : Plane} {m : Mark}
variable {A z : ℝ} {b : Logbook A C z}
namespace Excerpt
variable (e : Excerpt o θ v t b)
include e

theorem regular : Watch.Regular {z} := by
  obtain ⟨_,hp⟩ := e.typical.exists_pair
  exact hp.left.moving

theorem clock {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun k : ℕ => log (log (τ/Duration.left o θ v (b.w.bit k+t)))/k)
      atTop (𝓝 Entropy.h) := by
  apply (b.speed hτ e.regular (mem_singleton _)).congr'
  refine .of_forall fun k => ?_
  dsimp only
  rw [Logbook.clock,e.left (b.geodesic.zero.ge.trans (b.w.start k))]

theorem words {k : ℕ} (u : GaussWords k) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      if b.block k i = u.val then (1:ℝ) else 0) atTop (𝓝 (gaussMass k u)) :=
  let ⟨_,hp⟩ := e.typical.exists_pair
  hp.single b u

theorem blocks {s : Ranks.Alignment} (hs : Deviation.Matching s s)
    {k : ℕ} {F : Ranks.Window k → ℝ} {M : ℝ} (hf : ∀ w, |F w| ≤ M)
    (hc : ∀ᵐ q ∂Ranks.diagonal, ContinuousAt F (Ranks.ideal k q)) :
    Tendsto (Ranks.average F b.reading b.reading s s) atTop
      (𝓝 (∫ q, F (Ranks.ideal k q) ∂Ranks.diagonal)) :=
  let ⟨_,hp⟩ := e.typical.exists_pair
  (hp.continuous.diag hs).limit b.follows b.follows hf hc

theorem ranks {s : Ranks.Alignment} (hs : Deviation.Matching s s)
    {k : ℕ} {F : Ranks.Window k → ℝ} {M : ℝ} (hm : Measurable F) (hf : ∀ w, |F w| ≤ M)
    (hc : ∀ᵐ w ∂Ranks.blocks Ranks.diagonal k, ContinuousAt F w) :
    Tendsto (Ranks.average F b.rank b.rank s s) atTop
      (𝓝 (∫ w, F w ∂Ranks.blocks Ranks.diagonal k)) :=
  let ⟨_,hp⟩ := e.typical.exists_pair
  (hp.continuous.diag hs).blocks_limit b.follows b.follows hm hf hc

theorem powers {c : ℝ} (hm : Instant.moving b.a.o c (b.θ 0) b.start) :
    let data := Instant.matrix o θ v
    let bit := fun k => b.w.bit k+t
    let hit := fun k => b.w.hit k+t
    Tendsto (fun i => Instant.prediction (data (bit i))/Duration.left o θ v (bit i))
      atTop (𝓝 1) ∧
    Tendsto (fun i => Instant.prediction (data (bit i))/
      (proper o θ v (bit (i+1))-proper o θ v (bit i))) atTop (𝓝 1) ∧
    Tendsto (fun i => Optics.balance (data (bit i))) atTop (𝓝 1) ∧
    Tendsto (fun i => Optics.balance (data (hit i))) atTop (𝓝 1) := by
  obtain ⟨h1,h2,h3,h4⟩ := b.asymptotic hm
  have hb (i) := b.geodesic.zero.ge.trans (b.w.start i)
  refine ⟨h1.congr' (.of_forall fun i => ?_),h2.congr' (.of_forall fun i => ?_),
    h3.congr' (.of_forall fun i => ?_),h4.congr' (.of_forall fun i => ?_)⟩
  · rw [e.matrix (hb i),e.left (hb i)]
  · dsimp only
    rw [e.matrix (hb i),Logbook.next,e.starts.elapsed e.geodesic (hb (i+1)),
      e.starts.elapsed e.geodesic (hb i),add_sub_add_right_eq_sub,e.angle,e.velocity]
  · rw [e.matrix (hb i)]
  rw [e.matrix (b.geodesic.zero.ge.trans (b.w.begin i))]

end Excerpt

end
end Tidal.Generic
