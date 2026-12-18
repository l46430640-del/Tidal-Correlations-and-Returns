import Tidal.Science.Raw
import Tidal.Domain.Along
import Tidal.Weaver.Areal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover Selection Domain
open scoped ENNReal Classical

/-! Families of full initial data and of global solutions.
The common metric, offset in the polarization, and every radial
solution are chosen before choosing any launch. -/

structure Experiment (δ d C σ l c : ℝ) (u : Flux.Base) (D : Set ℝ) where
  setup : Design δ d C σ u
  selection : Choice C σ u l D
  f : ℝ → Train
  base : realize C d u l (f 0)
  train : ∀ ε, realize C d u (l+step D ε) (f ε)
  space : ℝ → Solution (u 0)
  evolves : ∀ ε, Global (space ε) (Domain.initial u c l (Data.margin d) (step D ε))

variable {δ d C σ l q c x y t s ε : ℝ} {u : Flux.Base} {D : Set ℝ} {a : Train}

theorem feasible (h : Design δ d C σ u)
    (g : Choice C σ u l D) (c : ℝ) : Nonempty (Experiment δ d C σ l c u D) := by
  choose f hf using fun ε => h.realizes (g.all ε)
  choose z hz using fun ε => solve Weaver.areal h.toSetup g.base c (step D ε)
  exact ⟨h,g,f,by simpa [step] using hf 0,hf,z,hz⟩

theorem experiments (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧
      0 < volume {l | ∃ D, ∀ c, Nonempty (Experiment δ d C σ l c u D)} := by
  obtain ⟨d,C,h⟩ := design hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,h'⟩ := h A
  refine ⟨u,σ,hu,h'.arcs,(positive_bases h').trans_le (measure_mono ?_)⟩
  rintro l ⟨D,hD⟩
  exact ⟨D,feasible h' hD⟩

namespace Logbook
variable {A : ℝ} (b : Logbook A C x)

def point (t : ℝ) := (b.a.o.T t,b.θ t)

theorem starts : b.point 0 = (A,b.θ 0) := by
  have he := b.initial
  rw [Train.T,b.track.launch,b.geodesic.zero] at he
  exact Prod.ext he rfl

theorem connected {z : Solution A} (h : patch z b.a.o c b.θ) (ht : 0 ≤ t) :
    Domain.connected z (A,b.θ 0) (b.point t) := by
  have ht' := b.geodesic.zero.le.trans ht
  rw [← b.starts,point,point,← b.geodesic.zero]
  apply Domain.follows ht' _ (fun _ hu => h.at_point hu.1)
  intro u hu
  obtain ⟨v,hv,he⟩ := travels b.geodesic _ hu.1
  refine ⟨_,he,?_⟩
  rw [abs_mul,abs_of_pos (b.a.o.rpos hu.1)]
  exact mul_le_of_le_one_right (b.a.o.rpos hu.1).le hv

end Logbook

namespace Experiment
variable (e : Experiment δ d C σ l c u D)

def Left (b : Logbook (u 0) C x) := b.a = e.f 0 ∧ b.θ 0 ∈ Data.first d
def Right (ε : ℝ) (b : Logbook (u 0) C y) := b.a = e.f ε ∧ b.θ 0 ∈ Data.second d

theorem left {b : Logbook (u 0) C x} (h : e.Left b) (ε : ℝ) :
    patch (e.space ε) b.a.o c b.θ := by
  have ha : Launch b.a (datum u l) := h.1.symm ▸ e.base.1
  have hθ : b.θ b.a.o.a ∈ Data.first d := by rw [b.geodesic.zero]; exact h.2
  refine local_copy (fun _ ht => (e.setup.left ha hθ b.path ht).2) ?_
  intro s hs y hy
  exact agreement (by simp : |(1:ℝ)| = 1) ha hs b.track.tail (e.evolves ε)
    (fun _ ht => Data.cover_left e.setup.arcs.buffer ha ht c _) hy

theorem right {b : Logbook (u 0) C y} (h : e.Right ε b) :
    patch (e.space ε) b.a.o c b.θ := by
  have ha : Launch b.a (datum u (l+step D ε)) := h.1.symm ▸ (e.train ε).1
  have hθ : b.θ b.a.o.a ∈ Data.second d := by rw [b.geodesic.zero]; exact h.2
  refine local_copy (fun _ ht => (e.setup.right ha hθ b.path ht).2) ?_
  intro s hs y hy
  exact agreement (by simp : |(-1:ℝ)| = 1) ha hs b.track.tail (e.evolves ε)
    (fun _ ht => Data.cover_right e.setup.arcs.buffer ha ht c) hy

theorem separated {b : Logbook (u 0) C x} {b' : Logbook (u 0) C y}
    (h : e.Left b) (h' : e.Right ε b') (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ¬connected (e.space ε) (b.point t) (b'.point s) ∧
    ¬connected (e.space ε) (b'.point s) (b.point t) :=
  isolated e.setup.toSetup (e.evolves ε) e.selection.base (e.selection.all ε) h.2 h'.2
    (b.connected (e.left h ε) ht) (b'.connected (e.right h') hs)

end Experiment

end
end Tidal.Letter
