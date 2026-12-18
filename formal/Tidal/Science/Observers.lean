import Tidal.Science.Logbook

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The selections are made in the order of the physical
quantifiers. In particular all directions on an arc share one
radial solution. -/

open Selection

variable {δ d C σ l c ε : ℝ} {u : Flux.Base} {a : Train} {θ : ℝ → ℝ}
  {v : ℝ → Particle.Velocity} {D : Set ℝ}

theorem Design.track (h : Design δ d C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) (hv : Particle.Geodesic a.o θ v)
    (ht : θ 0 ∈ Data.first d ∪ Data.second d) : Cutoff.Track a θ C (Data.margin d) :=
  let e := controlled h.family hl ha
  ⟨e,ha.zero.trans ha.start.symm,h.stable a e ha.T_eq.symm,
    h.through hl ha (travels hv) ht⟩

theorem Design.books (h : Design δ d C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) (hv : Particle.Geodesic a.o θ v)
    (ht : θ 0 ∈ Data.first d ∪ Data.second d) :
    ∃ b : Logbook (u 0) C (Selection.record u l), b.a = a ∧ b.θ = θ ∧ b.v = v := by
  obtain ⟨j,hj,w,r,_⟩ := h.observe hl ha hv ht
  exact ⟨⟨a,j,θ,v,w,_,ha.T_eq,h.arcs.buffer,hv,h.track hl ha hv ht,hj,r⟩,rfl,rfl,rfl⟩

theorem Design.launch (h : Design δ d C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) (c : ℝ) {x : ℝ} (hx : x ∈ Data.first d ∪ Data.second d)
    {w : Particle.Velocity} (hw : w.unit) :
    ∃ b : Logbook (u 0) C (Selection.record u l), b.a = a ∧ b.θ 0 = x ∧ b.start = w := by
  obtain ⟨hg,hx',hw'⟩ := Particle.all_directions ha.start c x w hw
  obtain ⟨b,hb,he,hv⟩ := h.books hl ha hg (hx'.symm ▸ hx)
  exact ⟨b,hb,by rwa [he],by rwa [Logbook.start,hv]⟩

def realize (C d : ℝ) (u : Flux.Base) (l : ℝ) (a : Train) :=
  Launch a (datum u l) ∧
  ∀ x ∈ Data.first d ∪ Data.second d, ∀ v : Particle.Velocity, v.unit →
    ∃ b : Logbook (u 0) C (Selection.record u l), b.a = a ∧ b.θ 0 = x ∧ b.start = v

theorem Design.realizes (h : Design δ d C σ u) (hl : l ∈ selected C σ u) :
    ∃ a, realize C d u l a := by
  obtain ⟨a,ha⟩ := Selection.launch hl.1.1 rfl
  exact ⟨a,ha,fun _ hx _ hv => h.launch hl ha 0 hx hv⟩

theorem Design.simultaneous (h : Design δ d C σ u) (g : Choice C σ u l D) :
    ∃ f : ℝ → Train, realize C d u l (f 0) ∧ ∀ ε ∈ D, realize C d u (l+ε) (f ε) := by
  choose f hf using fun ε => h.realizes (g.all ε)
  refine ⟨f,by simpa [step] using hf 0,fun ε hε => ?_⟩
  simpa only [step,if_pos hε] using hf ε

end
end Tidal.Letter
