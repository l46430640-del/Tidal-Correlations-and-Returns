import Tidal.Echo.Network
import Tidal.Echo.Detection

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

open Letter
variable {δ d C σ l c : ℝ} {E D : Set ℝ} {u : Flux.Base}

def Experiments (p : Letter.Family δ d C σ l c u D) (E : Set ℝ) :=
  ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
    ∃ (b : Logbook (u 0) C (Selection.record u l))
      (r : ∀ m : E, Logbook (u 0) C (Selection.record u m)),
      (∀ ε, Station (p.world ε).g b x v d) ∧
      (∀ m : E, Station (p.world (m-l)).g (r m) y t d ∧ ApartOn p (m-l) b (r m)) ∧
      ∀ (a : Axes b) (j : ℕ → Scan.Cut)
        (e : ∀ m : E, Axes (r m)) (k : E → ℕ → Scan.Cut),
        let X := a.signal (p.world 0).g
        let Y (m : E) := (e m).signal (p.world (m-l)).g
        (∀ ε, ∀ (a' : Axes b) (j' : ℕ → Scan.Cut),
          Scan.word (a'.signal (p.world ε).g) j' = Scan.word X j ∧
          Scan.lengths (a'.signal (p.world ε).g) j' = Scan.lengths X j) ∧
        Outcomes E l (Scan.word X j) (Scan.lengths X j)
          (fun m => Scan.word (Y m) (k m)) (fun m => Scan.lengths (Y m) (k m))

theorem experiments {p : Letter.Family δ d C σ l c u D} (h : Network p E)
    (ho : Outcomes E l (bits (Selection.record u l)) (digit (Selection.record u l))
      (fun m => bits (Selection.record u m)) (fun m => digit (Selection.record u m))) :
    Experiments p E := by
  intro x hx y hy v t hv ht
  obtain ⟨b,hb,he⟩ := h x hx y hy v t hv ht
  choose r hr using fun m : E => he m m.2
  refine ⟨b,r,hb,hr,fun a j e k => ?_⟩
  dsimp only
  obtain ⟨h1,h2⟩ := (hb 0).scan a j
  rw [h1,h2]
  refine ⟨fun ε a' j' => (hb ε).scan a' j',?_⟩
  have hw := fun m => (hr m).1.scan (e m) (k m)
  rwa [funext (fun m => (hw m).1),funext (fun m => (hw m).2)]

/-- One and the same smooth curve, with the observers chosen after
the expansion set and the ordinary and exceptional alternatives. -/
theorem exists_exceptions (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ E : Set ℝ, IsCompact E ∧ 0 < volume E ∧ Thick E ∧ E ⊆ Selection.selected C σ u ∧
        Uniform E (Selection.record u) ∧ (∀ m ∈ E, Diagonal (Selection.record u m)) ∧
        ∀ᵐ l ∂volume.restrict E, l ∈ E ∧
          (∀ᵐ m ∂volume.restrict E, PairData (Selection.record u l) (Selection.record u m)) ∧
          ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
            ∀ c, ∃ p : Letter.Family δ d C σ l c u D,
              p.Complete (fun j => Recurrence.power j) ∧ Experiments p E := by
  obtain ⟨d,C,h⟩ := exists_full_letter hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,hd,hr,S,_,⟨K,hK,hk,hv⟩,hs,_,hl⟩ := h A
  have hK' : Available δ d C σ u (fun j => Recurrence.power j) K := by
    intro m hy
    obtain ⟨D,_,_,_,_,hh⟩ := hl _ (hK hy)
    exact ⟨D,hh⟩
  obtain ⟨E,he,hc,hp,ht,hf⟩ := select (hK'.family (nonempty_of_measure_ne_zero hv.ne'))
    (hK.trans hs) hk hv
  have hs' := (he.trans hK).trans hs
  have ha : Available δ d C σ u (fun j => Recurrence.power j) E := fun _ hy => hK' _ (he hy)
  refine ⟨u,σ,hu,hd,hr,E,hc,hp,ht,hs',hf,?_,?_⟩
  · intro m hy
    obtain ⟨D,hD⟩ := ha m hy
    obtain ⟨p,_⟩ := hD 0
    exact p.selection.law.original
  filter_upwards [ae_restrict_mem hc.measurableSet,ha.outcomes hs' hc ht hp] with x hx ho
  obtain ⟨D,hD,hp,hf,hc⟩ := ha.network hr x hx
  refine ⟨hx,ho.1,D,hD,hp,hf,fun c => ?_⟩
  obtain ⟨p,hp,hn⟩ := hc c
  exact ⟨p,hp,experiments hn ho.2⟩

open Letter
variable {E : Set ℝ} {x : ℝ} {U : ℕ → Bool} {V : E → ℕ → Bool}
  {D : ℕ → ℕ} {L : E → ℕ → ℕ}

/-- The residual set has points arbitrarily near the base on its
positive side. The ordinary limit does not exist at any of them. -/
theorem Outcomes.nearby (h : Outcomes E x U D V L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : E, (y:ℝ)-x ∈ Ioo 0 δ ∧ (¬∃ a, Tendsto (Scan.fraction U (V y)) atTop (𝓝 a)) ∧
      ∀ a ∈ Icc (0:ℝ) (1-2*Ranks.memory), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (Scan.fraction U (V y) ∘ ψ) atTop (𝓝 a) := by
  obtain ⟨ε,he,hy,_⟩ := h.single 0 0 δ hδ
  obtain ⟨S,_,hd,hh⟩ := h.residual
  have hu : IsOpen {y : E | (y:ℝ)-x ∈ Ioo 0 δ} :=
    isOpen_Ioo.preimage (continuous_subtype_val.sub continuous_const)
  obtain ⟨y,hS,hδ'⟩ := hd.exists_mem_open hu
    ⟨⟨x+ε,hy⟩,show x+ε-x ∈ Ioo 0 δ by rwa [add_sub_cancel_left]⟩
  have ht := (hh y hS).2
  refine ⟨y,hδ',?_,fun a ha => (ht a ha).tendsto_subseq⟩
  rintro ⟨a,ha⟩
  have same (b) (hb : b ∈ Icc (0:ℝ) (1-2*Ranks.memory)) : b = a := by
    obtain ⟨ψ,hp,hq⟩ := (ht b hb).tendsto_subseq
    exact tendsto_nhds_unique hq (ha.comp hp.tendsto_atTop)
  have hp : (1/2:ℝ) < 1-2*Ranks.memory := by linarith [Ranks.deficit]
  linarith only [same 0 ⟨le_rfl,by linarith⟩,same (1/2) ⟨by norm_num,hp.le⟩]

end
end Tidal.Echo
