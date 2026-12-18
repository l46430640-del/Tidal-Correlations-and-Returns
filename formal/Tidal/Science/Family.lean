import Tidal.Science.Common
import Tidal.Vacuum.World
import Tidal.Finite.Strict

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The Cauchy data vary on an entire real line. The set D
restricts the two-record conclusions, not the initial data or
the existence of the spacetime or the undisturbed record. -/

open Domain Vacuum Selection
variable {δ d C σ l c x y t ε : ℝ} {u : Flux.Base} {D : Set ℝ}

structure Family (δ d C σ l c : ℝ) (u : Flux.Base) (D : Set ℝ) where
  setup : Design δ d C σ u
  selection : Choice C σ u l D
  world : ∀ ε : ℝ, World u c l (Data.margin d) ε
  f : ℝ → Train
  train : ∀ ε, realize C d u (l+step D ε) (f ε)
  separated : ∀ a : Train, Controlled a C → u 0 = a.T 0 → ∀ j, Finite.Strict a j (Data.margin d)

theorem construct (h : Design δ d C σ u)
    (g : Choice C σ u l D)
    (hs : ∀ a : Train, Controlled a C → u 0 = a.T 0 → ∀ j, Finite.Strict a j (Data.margin d))
    (c : ℝ) : Nonempty (Family δ d C σ l c u D) := by
  choose f hf using fun ε => h.realizes (g.all ε)
  obtain ⟨z⟩ := worlds (Data.nonzero g.base) h.arcs.buffer c l
  exact ⟨h,g,z,f,hf,hs⟩

theorem families_for (hδ : 0 < δ) {P : Pair → Prop}
    (hp : ∀ᵐ q ∂area, P q) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      0 < volume {l | ∃ D, (∀ ε ∈ D, P (Selection.record u l,phases u l D ε)) ∧
        ∀ c, Nonempty (Family δ d C σ l c u D)} := by
  obtain ⟨d,C,h⟩ := design hδ
  obtain ⟨_,_,_,hs⟩ := h 0
  obtain ⟨B,hB⟩ := Finite.strict C hs.arcs.buffer
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,h'⟩ := h (max A B)
  refine ⟨u,σ,(le_max_left _ _).trans hu,h'.arcs,h'.family.positive.trans_le (measure_mono_ae ?_)⟩
  apply (ae_restrict_iff' (measurable_selected C σ u)).mp
  filter_upwards [choices_for h' hp] with l hl
  obtain ⟨D,hD,hs⟩ := hl
  exact ⟨D,hs,construct h' hD fun a ha ht =>
    hB a ha (((le_max_right _ _).trans hu).trans ht.le)⟩

theorem families (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      0 < volume {l | ∃ D, ∀ c, Nonempty (Family δ d C σ l c u D)} := by
  simpa using families_for hδ (P := fun _ => True) (.of_forall fun _ => trivial)

variable {A r : ℝ}

structure Actual (g : Weaver.Metric) (b : Logbook A C x) : Prop where
  path : ∀ X Y : ℝ, ∃ ξ η : ℝ → ℝ, ξ 0 = X ∧ η 0 = Y ∧
    Fall g b.a.o.T ξ η b.θ (Particle.proper b.a.o b.θ b.v) b.v
  measurement : ∀ t ≥ 0, Vacuum.reading g (Weaver.radius (b.point t)) (b.v t) = b.tide t

theorem actual {b : Logbook (u 0) C x} {z : World u c l r ε}
    (hp : patch z.space b.a.o c b.θ) : Actual z.g b :=
  ⟨fall z.regular hp b.geodesic,fun _ ht => measures z.regular hp b.geodesic ht⟩

namespace Family
variable (p : Family δ d C σ l c u D)

def experiment : Experiment δ d C σ l c u D :=
  ⟨p.setup,p.selection,p.f,by simpa [step] using p.train 0,p.train,
    fun ε => (p.world (step D ε)).space,fun ε => (p.world (step D ε)).evolves⟩

theorem left {b : Logbook (u 0) C x} (h : p.experiment.Left b) (ε : ℝ) :
    patch (p.world ε).space b.a.o c b.θ := by
  have ha : Launch b.a (datum u l) := h.1.symm ▸ p.experiment.base.1
  have hθ : b.θ b.a.o.a ∈ Data.first d := by rw [b.geodesic.zero]; exact h.2
  refine local_copy (fun _ ht => (p.setup.left ha hθ b.path ht).2) ?_
  intro s hs y hy
  exact agreement (by simp : |(1:ℝ)| = 1) ha hs b.track.tail (p.world ε).evolves
    (fun _ ht => Data.cover_left p.setup.arcs.buffer ha ht c ε) hy

theorem restriction (he : ε = 0 ∨ ε ∈ D) : p.experiment.space ε = (p.world ε).space := by
  change (p.world (step D ε)).space = _
  have hh : step D ε = ε := by rcases he with rfl | h <;> simp [step, *]
  rw [hh]

theorem right {b : Logbook (u 0) C y} (h : p.experiment.Right ε b) (he : ε = 0 ∨ ε ∈ D) :
    patch (p.world ε).space b.a.o c b.θ := p.restriction he ▸ p.experiment.right h

theorem observers {v w : Particle.Velocity}
    (hx : x ∈ Data.first d) (hy : y ∈ Data.second d) (hv : v.unit) (hw : w.unit) :
    ∃ (b : Logbook (u 0) C (Selection.record u l)) (r : ∀ ε, Logbook (u 0) C (phases u l D ε)),
      p.experiment.Printed b r ∧ b.θ 0 = x ∧ b.start = v ∧
      (∀ ε, Actual (p.world ε).g b) ∧
      (∀ ε, ε = 0 ∨ ε ∈ D → (r ε).θ 0 = y ∧ (r ε).start = w ∧ Actual (p.world ε).g (r ε)) := by
  obtain ⟨b,r,h,hx',hv',hh⟩ := p.experiment.observe hx hy hv hw
  exact ⟨b,r,h,hx',hv',fun ε => actual (p.left h.1 ε),
    fun ε he => ⟨(hh ε).1,(hh ε).2,actual (p.right (h.2 ε) he)⟩⟩

end Family

end
end Tidal.Letter
