import Tidal.Science.Main
import Tidal.Scan.Realignment

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical


open MeasureTheory Selection Data

/-- Existence form of the jump, using proper-time signals. The witnesses
also retain the geometry, isolation and quantitative estimates. -/
theorem exists_signal_jump {δ : ℝ} (hδ : 0 < δ) :
    ∃ d C u σ l D, Arcs δ d ∧ D ⊆ Ioi (0:ℝ) ∧ RightFull D ∧
      ∀ c, ∃ p : Family δ d C σ l c u D, p.Geometry ∧
      (∀ ε, let m := Torus.length (p.world ε).regular (Data.area_pos u)
        (1-δ)*m univ < m (Torus.base '' Data.first d ∪ Torus.base '' Data.second d)) ∧
      ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
        ∃ (b : Logbook (u 0) C (Selection.record u l))
          (r : ∀ ε, Logbook (u 0) C (phases u l D ε)),
          p.Pairing (fun j => Recurrence.power j) x y v t b r ∧
          ∀ (left : ℝ → Axes b) (right : ∀ ε, Axes (r ε)) (a e : ℝ → ℕ → Scan.Cut),
          let U ε := Scan.word ((left ε).signal (p.world ε).g) (a ε)
          let V ε := Scan.word ((right ε).signal (p.world ε).g) (e ε)
          U 0 = V 0 ∧
          (∀ ε ∈ D, ∀ i j, Tendsto (Scan.joint (U ε) (V ε) i j 0 0) atTop (𝓝 (1/4))) ∧
          Tendsto (fun ε => limUnder atTop (Scan.fraction (U ε) (V ε))) (𝓝[D] 0) (𝓝 (1/2)) ∧
          Tendsto (fun n => limUnder (𝓝[D] 0) (fun ε => Scan.fraction (U ε) (V ε) n)) atTop (𝓝 0) ∧
          TendstoUniformlyOn
            (fun ε n => Scan.fraction (U ε) (V ε) n - max (1-log (1/ε)/Entropy.h/n) 0 / 2)
            (fun _ => 0) (𝓝[D] 0) (Ioi 0) ∧
          Scan.EditLaw D U V := by
  obtain ⟨d,C,h⟩ := exists_full_letter hδ
  obtain ⟨u,σ,_,ha,_,S,_,⟨K,hs,_,hk⟩,_,_,hl⟩ := h 0
  obtain ⟨l,hk'⟩ := nonempty_of_measure_ne_zero hk.ne'
  obtain ⟨D,_,hp,hf,_,hc⟩ := hl l (hs hk')
  refine ⟨d,C,u,σ,l,D,ha,hp,hf,fun c => ?_⟩
  obtain ⟨p,h⟩ := hc c
  refine ⟨p,h.geometry,h.arcs,?_⟩
  intro x hx y hy v t hv ht
  obtain ⟨b,r,z⟩ := h.pair x hx y hy v t hv ht
  refine ⟨b,r,z,fun left right a e => ?_⟩
  have s := (z.scans left right a e).1
  exact ⟨s.same,fun ε hε i j => s.product ε hε i j 0 0,s.infinite,s.finite,s.curve,
    z.edits left right a e⟩

end
end Tidal.Letter
