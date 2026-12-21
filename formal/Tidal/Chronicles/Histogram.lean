import Tidal.Chronicles.Brackets
import Tidal.Chronicles.Physical
import Tidal.Chronicles.Census
import Tidal.Chronicles.Intensity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

structure Response (E : Set ℝ) (F : ℝ → ℝ) (Y : ℝ → Images.Triple) : Prop where
  close : ∀ ε > 0,
    ∀ᶠ t in atTop, t ∈ E → dist (Y t) (Images.curve (F t)) < ε
  law : ∀ u v, 1 ≤ u → u < v → ∀ B, Images.Bin u v B → ∀ G : Images.Triple → ℝ,
    Continuous G → ∀ᶠ s in atTop, Tendsto (fun t =>
      (∑ᶠ z ∈ samples E F B ∩ Ico s t, G (Y z)) /
      ((samples E F B ∩ Ico s t).ncard:ℝ)) atTop
      (𝓝 ((∫ y in u..v, G (Images.curve y)/y)/(log v-log u)))

theorem response (e : Origin o C d a x J) (s : Live a d R E F) (p : Path o ψ δ) :
    Response E F (fun t => triple o ψ (prior a R d t) (next a R d t)) := by
  have hh := linked (ψ := ψ) e.later s
  constructor
  · intro ε hε
    have ht := Images.synchronous e.control (journey e.later p) (Stream.precise s).accurate hε
    filter_upwards [covers s,eventual s (hh.and ht)] with t h₁ h₂ h₃
    obtain ⟨i,rfl⟩ := h₁.mp h₃
    rw [(h₂ i rfl).1]
    exact (h₂ i rfl).2
  exact fun _ _ hu hv _ hB _ hG => weighted e s p hu hv hB hG hh

/-- One pair of windows per event, shared by all paths on which the triple is read. -/
theorem histogram (h : Survey o C) (p : Path o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit) (m : Device) :
    ∃ L U : ℝ → ℝ, (∀ᶠ t in atTop, t ∈ m.events o γ → L t < t ∧ t < U t) ∧
      (∀ b, ∀ᶠ t in atTop, t ∈ m.events o γ → b ≤ L t) ∧
      ∀ ψ ε, Path o ψ ε →
        Response (m.events o γ) (m.value o γ V) (fun t => triple o ψ (L t) (U t)) ∧
        Visible (m.events o γ) (m.value o γ V) o ψ L U := by
  obtain ⟨d,_,a,x,J,e⟩ := origin h 0
  have s := e.stream p hv m
  let R := m.times a (shift d γ)
  refine ⟨prior a R d,next a R d,?_,?_,fun _ _ p' => ⟨response e s p',visible e s p'⟩⟩
  swap
  · intro b
    have hi : Tendsto (Passage.incoming a) atTop atTop :=
      Passage.later tendsto_id ((Passage.bands a).mono fun _ h => h.left.1.arc)
    have hl := tendsto_atTop_add_const_right atTop d hi
    filter_upwards [covers s,eventual s ((identifies s d).and
      (hl.eventually (eventually_ge_atTop b)))] with t hc ht he
    obtain ⟨i,rfl⟩ := hc.mp he
    simp only [prior,R,(ht i rfl).1]
    exact (ht i rfl).2
  have hb := brackets e.control e.chain (journey e.later p) m
  filter_upwards [covers s,eventual s ((identifies s d).and hb)] with t hc ht he
  obtain ⟨i,rfl⟩ := hc.mp he
  obtain ⟨hr,hl,hu⟩ := ht i rfl
  dsimp only [prior,next,R]
  rw [hr]
  exact ⟨add_lt_add_left hl d,add_lt_add_left hu d⟩

end
end Tidal.Chronicles
