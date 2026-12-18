import Tidal.Counting.Bits

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! A physical observer's complete bit sequence on the two arcs,
for every initial velocity. -/

open BianchiIX Selection

structure Prepared (δ d C σ : ℝ) (u : Flux.Base) : Prop extends Setup δ d C σ u where
  accurate : ∀ a : Train, Controlled a C → u 0 = a.T 0 → ∀ j, Verified a j (margin d)

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ → ℕ} {δ d C σ l x : ℝ} {u : Flux.Base}
  {v : ℝ → Particle.Velocity} {w : Duration.Schedule a j}

theorem prepared (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Prepared δ d C σ u := by
  obtain ⟨d,C,hs⟩ := setups hδ
  obtain ⟨_,_,_,hh⟩ := hs 0
  obtain ⟨B,hb⟩ := verified C hh.arcs.buffer
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,he⟩ := hs (max A B)
  exact ⟨u,σ,(le_max_left _ _).trans hu,he,fun a h ht =>
    hb a h (((le_max_right _ _).trans hu).trans ht.le)⟩

def travelling (o : Orbit) (θ : ℝ → ℝ) :=
  ∀ t, o.a ≤ t → ∃ w, |w| ≤ 1 ∧ HasDerivAt θ (o.R t*w) t

theorem travels (h : Particle.Geodesic a.o θ v) : travelling a.o θ := by
  intro t ht
  rw [h.zero] at ht
  refine ⟨_,?_,h.angle _ ht⟩
  have hu := h.unit t ht
  rw [abs_div,abs_of_pos hu.1,div_le_one hu.1]
  exact (Particle.Velocity.spatial hu).2.2.2.le

theorem Prepared.through (h : Prepared δ d C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) (hc : travelling a.o θ)
    (ht : θ 0 ∈ first d ∪ second d) : complete a θ (margin d) := by
  have e := controlled h.family hl ha
  have ht' : θ a.o.a ∈ first d ∪ second d := ha.start.symm ▸ ht
  have hp := Data.path e.tail (θ := θ) (by
    intro t he
    obtain ⟨w,hw,hv⟩ := hc _ he
    refine ⟨_,hv,?_⟩
    rw [abs_mul,abs_of_pos (a.o.rpos he)]
    exact mul_le_of_le_one_right (a.o.rpos he).le hw)
  refine fun i => ⟨h.accurate a e ha.T_eq.symm i,fun t hh => ⟨?_,hc t (active hh)⟩⟩
  rcases ht' with ht'|ht'
  · linarith only [(h.left ha ht' hp (active hh)).1,h.arcs.buffer,le_abs_self (sin (θ t))]
  linarith only [(h.right ha ht' hp (active hh)).1,h.arcs.buffer,neg_le_abs (sin (θ t))]

def observed (a : Train) (θ : ℝ → ℝ) (w : Duration.Schedule a j) (k : ℕ) :=
  readBit a θ (w.bit k)

theorem Record.word (r : Record a j θ w) (hc : Timing.Chain a x j C)
    (h : complete a θ δ) :
    observed a θ w = fun k => Deviation.bit (gaussMap^[k] x) := by
  funext k
  exact decide_eq_decide.mpr (r.read hc h k)

theorem Prepared.observe (h : Prepared δ d C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) (hc : Particle.Geodesic a.o θ v)
    (ht : θ 0 ∈ first d ∪ second d) :
    ∃ j, Timing.Chain a (Selection.record u l) j C ∧
      ∃ w : Duration.Schedule a j, Record a j θ w ∧
      observed a θ w = fun k => Deviation.bit (gaussMap^[k] (Selection.record u l)) := by
  obtain ⟨j,hj⟩ := Timing.chain h.family hl ha
  have he := h.through hl ha (travels hc) ht
  obtain ⟨w,hw⟩ := Pulse.record hj he
  exact ⟨j,hj,w,hw,hw.word hj he⟩

end
end Tidal.Pulse
