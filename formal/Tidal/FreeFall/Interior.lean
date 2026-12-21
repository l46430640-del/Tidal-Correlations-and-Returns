import Tidal.FreeFall.Strip
import Tidal.SliceRank.Arc

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

variable {J K : Set ℝ} {G W : World}

open Insertion

def change (s : Model) (h : Solution s.P W) : Model :=
  { s with g := W, solution := h }

def inset (P d : ℝ) := min (2*d) ((P+4*d)/8)

theorem bounds (h : Split s.P s.A d s.g G W) :
    d < inset s.P d ∧ 4*inset s.P d < s.P ∧ large s.P (inset s.P d) ⊆ large s.P d := by
  have hi : d < inset s.P d :=
    lt_min (by linarith only [h.margin]) (by linarith only [h.wide])
  refine ⟨hi,?_,fun x hx => ⟨?_,?_⟩⟩
  · linarith only [h.wide,show inset s.P d ≤ (s.P+4*d)/8 from min_le_right ..]
  · linarith only [hi,hx.1]
  · linarith only [hi,hx.2]

structure Interior (s b : Model) (d : ℝ) : Prop where
  wide : 4*inset s.P d < s.P
  open_length : d/32 < d/16
  separate : Disjoint (large s.P (inset s.P d)) (quiet d)
  inside : large s.P (inset s.P d) ⊆ Ioo 0 s.P
  quiet_inside : quiet d ⊆ Ioo 0 s.P
  retain : ∃ E ≥ s.A, From E s.g b.g (quiet d)
  independent : ∃ E ≥ s.A, Rigidity.Rank
    (strip E (Ioo (2*inset s.P d) (s.P-2*inset s.P d)))
    (fun p => (b.scalar p).re) (fun p => (b.scalar p).im)
  slices : ∃ E ≥ s.A, ∀ T > E, ∃ D : Finset ℝ, D.card ≤ 6 ∧
    ∀ x ∈ large s.P (inset s.P d), x ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (b.scalar q).re) (T,x),
        fderiv ℝ (fun q => (b.scalar q).im) (T,x)]
  normals : Records.Arc b (large s.P (inset s.P d))
  launches : Late b (large s.P (inset s.P d))

theorem interior (h : Split s.P s.A d s.g G W) : Interior s (change s h.solution) d := by
  obtain ⟨hi,hw,hsub⟩ := bounds h
  obtain ⟨_,hq,hd,ha,hb⟩ := h.arcs
  obtain ⟨E,hE,hg,hv⟩ := h.protects
  obtain ⟨z,C,hz⟩ := typical h.reference
  let b := change s h.solution
  have hr : From E G b.g (large s.P (inset s.P d)) :=
    fun t ht x hx => hg t ht x (hsub hx)
  have ho := fun x hx => hz.off x (ha hx)
  refine ⟨hw,hq,hd.mono_left hsub,hsub.trans ha,hb,⟨E,hE,hv⟩,?_,?_,
    Records.arc (s := b) (hz.represents.protected hr) hz.survey isCompact_Icc
      (fun x hx => ho x (hsub hx)),?_⟩
  · exact ⟨_,hE.trans (le_max_left ..),(hz.represents.protected (s := b)
      (J := Ioo (2*inset s.P d) (s.P-2*inset s.P d))
      (fun t ht x hx => hr t ht x (Ioo_subset_Icc_self hx))).rank (le_max_right ..) isOpen_Ioo⟩
  · obtain ⟨E,hE,ht⟩ := SliceRank.patch (g := b) h
    refine ⟨E,hE,fun T hT => ?_⟩
    obtain ⟨D,hD,hd⟩ := ht T hT
    refine ⟨D,hD,fun x hx => hd x ?_⟩
    change 2*d < x ∧ x < s.P-2*d
    constructor <;> linarith only [hi,hx.1,hx.2]
  apply FreeFall.late (s := b) hz.represents hz.survey hg isCompact_Icc ho (sub_pos.mpr hi)
  intro x hx y hy
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  constructor <;> linarith only [hl,hu,hx.1,hx.2,hi]

end
end Tidal.FreeFall
