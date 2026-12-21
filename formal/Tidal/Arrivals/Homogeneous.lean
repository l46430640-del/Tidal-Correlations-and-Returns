import Tidal.Arrivals.Step

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

theorem inserted (h : Homogeneous.Branch s.P s.g) (hf : Request S f)
    (hL : Includes s L B) (hε : 0 < ε) (k : ℕ) :
    ∃ W G J, ∃ hG : Solution s.P G,
      Insertion.Source s.P W ∧ Step s (change s hG) W J S f k L ε := by
  obtain ⟨W,G,J,hG,ht⟩ := Insertion.trial h s.period s.positive hf.tag hL.width hε k s.A
  let b := change s hG
  have hn : ∀ᵐ x ∂volume, x ∈ Ico 0 s.P →
      ∀ᶠ y in 𝓝 x, Mosaic.Tail W b.g (fun _ => y) → Records.Returns b y := by
    obtain ⟨z,C,hz⟩ := Replica.typical ht.source
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx hc
    filter_upwards [Ioo_mem_nhds (hc.1.lt_of_ne hx.symm) hc.2] with y hy he
    exact Records.normal hz.survey (hz.off y hy)
      (hz.represents.tail (s := b) (a := fun _ => y) he)
  refine ⟨W,G,J,hG,ht.source,ht.arcs,ht.inside,ht.physics,terminal ht.physics,ht.accuracy,
    standing (s := b) hf ht.arcs ht.physics ht.normals hn,fun μ hμ => ?_⟩
  apply pull (U := fun q => Insertion.Routed s.P W G
    (Prescription.path hG s.period s.positive s.A μ q)
    (Prescription.tag S f (Prescription.origin s.solution s.period s.positive s.A μ q)) ε)
    hL hμ (ht.flights μ (hμ.trans hL.range))
  refine .of_forall fun q hi => ?_
  apply move (R := Insertion.Stays s.P W b.g (track b μ q)) hf
  · exact hi
  intro he
  refine ⟨?_,stays (free b μ q) ht.source he⟩
  obtain ⟨n,hg,_⟩ := he
  exact ⟨n,hg⟩

end
end Tidal.Arrivals
