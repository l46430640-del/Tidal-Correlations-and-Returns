import Tidal.Alert.Measurement

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

open Echo

theorem along {ι : Type} {l : Filter ι} {Z : ℝ → ℝ} {E : Set ℝ}
    (h : Uniform E Z) (q : ι → E × E) {m : ι → ℝ}
    (hm : Tendsto m l atTop) (he : ∀ᶠ i in l, scale (q i) = m i) :
    Comparison l (Z '' E) Prod.snd (fun i => Z (q i).1) (fun i => Z (q i).2)
      m (fun i => index Z (q i)) (fun i => index Z (q i)) := by
  have hq : Tendsto q l (fine E) := tendsto_comap_iff.mpr
    (hm.congr' (he.mono fun _ he => he.symm))
  have hu := lengths h
  refine ⟨h.regular,hq.eventually hu.sites,hm,?_,?_⟩
  · exact (hu.extent.comp hq).congr' (he.mono fun i he => by simp only [Function.comp_apply,he])
  obtain ⟨K,hK,hp⟩ := hu.rate
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hq.eventually hp] with i hi hv
  rwa [hi] at hv

variable {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem section_for (p : Letter.Family δ d C σ l c u D) :
    ∃ E, Uniform E (Selection.record u) ∧ l ∈ E ∧ ∀ ε, l+Letter.step D ε ∈ E := by
  obtain ⟨S,hr,hx,hy⟩ := p.selection.law.control
  let E := {z | z ∈ Selection.selected C σ u ∧ Selection.record u z ∈ S}
  have hs : E ⊆ Selection.selected C σ u := fun _ he => he.1
  have hu : Uniform E (Selection.record u) := by
    refine Echo.of_section p.setup.family hs ?_
    have he : Selection.record u '' E ⊆ S := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
    refine ⟨fun x hx => hr.point x (he hx),fun δ hd => ?_⟩
    obtain ⟨B,hB,hb⟩ := hr.blocks _ hd
    exact ⟨B,hB,hb.mono fun _ hi _ hx => hi _ (he hx)⟩
  refine ⟨E,hu,⟨p.selection.base,hx⟩,fun ε => ⟨p.selection.all ε,?_⟩⟩
  by_cases he : ε ∈ D
  · exact hy ε he
  simpa [Letter.step,he] using hx

theorem joint (p : Letter.Family δ d C σ l c u D) :
    let X := fun _ : ℝ => Selection.record u l
    let Y := phases u l D
    (∃ S, Comparison (𝓝[D] 0) S Prod.fst X Y Crossover.m
      (fun ε => Crossover.gap (X ε) (Y ε)) (Crossover.depth (X 0))) ∧
    ∃ S, Comparison (𝓝[D] 0) S Prod.snd X Y Crossover.m
      (fun ε => splitAt (X ε) (Y ε)) (fun ε => splitAt (X ε) (Y ε)) := by
  have law := p.selection.law
  obtain ⟨L,hL,hl⟩ := p.scales
  refine ⟨binary law.toShared hL hl,?_⟩
  obtain ⟨E,hu,hx,hy⟩ := section_for p
  let q : ℝ → E × E := fun ε => (⟨l,hx⟩,⟨_,hy ε⟩)
  refine ⟨_,along hu q (Crossover.m_top.mono_left (nhdsWithin_mono _ law.positive)) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε he
  simp [scale,q,Letter.step,he,Crossover.m]

end
end Tidal.Alert
