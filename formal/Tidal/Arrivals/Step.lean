import Tidal.Arrivals.Box
import Tidal.Arrivals.Task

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

structure Step (r s : Model) (W : World) (J S : Set ℝ) (f : ℝ → ℝ) (k : ℕ) (L ε : ℝ) : Prop where
  arcs : Mosaic.Arcs J
  inside : J ⊆ Ico 0 r.P
  physics : Island.Kasner s.g J
  measured : Terminal s J
  close : Regularity.Close k r.A ε (Reduced.full s.g) (Reduced.full r.g)
  normals : volume {x ∈ Ico 0 r.P | ¬Standing s W J S f ε x} ≤ ENNReal.ofReal ε
  launches : ∀ μ, ‖μ‖ ≤ L → volume {q ∈ Voyage.range r.P L |
    ¬Moving s W S f ε (label r μ q) μ q} ≤ ENNReal.ofReal ε

theorem neighborhoods (ha : Mosaic.Arcs J) :
    ∀ᵐ x ∂volume, x ∈ J → J ∈ 𝓝 x := by
  obtain ⟨n,a,b,rfl⟩ := ha
  have hh : ∀ᵐ x ∂volume, ∀ i, x ≠ a i ∧ x ≠ b i :=
    ae_all_iff.mpr fun i => (volume.ae_ne (a i)).and (volume.ae_ne (b i))
  filter_upwards [hh] with x hx he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact mem_of_superset (Icc_mem_nhds (hi.1.lt_of_ne (hx i).1.symm)
    (hi.2.lt_of_ne (hx i).2)) (subset_iUnion (fun j => Icc (a j) (b j)) i)

theorem standing (hf : Request S f) (ha : Mosaic.Arcs J) (hk : Island.Kasner s.g J)
    (h : volume {x ∈ Ico 0 P |
      ¬Prescription.Successful W s.g J x (Prescription.tag S f x) ε} ≤ ENNReal.ofReal ε)
    (hr : ∀ᵐ x ∂volume, x ∈ Ico 0 P → ∀ᶠ y in 𝓝 x,
      Mosaic.Tail W s.g (fun _ => y) → Records.Returns s y) :
    volume {x ∈ Ico 0 P | ¬Standing s W J S f ε x} ≤ ENNReal.ofReal ε := by
  apply le_trans _ h
  apply measure_mono_ae
  filter_upwards [hr,neighborhoods ha] with x hx hi hc
  exact ⟨hc.1,fun he => hc.2 (stand hf he (hx hc.1) hi hk)⟩

def Typical (s : Model) := Prescription.Regular s.P s.A s.g

theorem regular (h : Typical s) (hf : Request S f) (hL : Includes s L B)
    (hε : 0 < ε) (k : ℕ) :
    ∃ G J, ∃ hG : Solution s.P G,
      Step s (change s hG) s.g J S f k L ε := by
  have ⟨o,κ,c,θ,C,hg,hs,he⟩ := h
  have h₀ : ∃ G J, ∃ hG : Solution s.P G, Prescription.Trial s.solution hG s.period s.positive
      s.A B ε k (Prescription.tag S f) J := by
    rw [← he]
    exact Prescription.trial hs hg hf.tag s.positive hL.width hε k
  obtain ⟨G,J,hG,ht⟩ := h₀
  let b := change s hG
  refine ⟨G,J,hG,ht.arcs,ht.inside,ht.physics,terminal ht.physics,ht.accuracy,
    standing (s := b) hf ht.arcs ht.physics ht.normals
      ((normals b h).mono fun _ hh _ => hh),fun μ hμ => ?_⟩
  apply pull (U := fun q => Prescription.Received s.g G
    (Prescription.path hG s.period s.positive s.A μ q)
    (Prescription.tag S f (Prescription.origin s.solution s.period s.positive s.A μ q)) ε)
    hL hμ (ht.flights μ (hμ.trans hL.range))
  filter_upwards [geodesics b h μ] with q hq hi
  apply move (R := Mosaic.Tail s.g b.g (track b μ q)) hf
  · exact hi
  exact fun he => ⟨⟨0,by simpa using he⟩,hq he⟩

end
end Tidal.Arrivals
