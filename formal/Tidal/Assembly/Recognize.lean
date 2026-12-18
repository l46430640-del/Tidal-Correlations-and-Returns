import Tidal.Assembly.Still
import Tidal.Bell.Cells
import Tidal.Watch.Uniform

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {l : S}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R : ℕ} {p : ℕ → ℝ}

def Aligned.westBeam (h : N.Aligned v) (r : Rider (Data.first d)) : Beam u C S r.x r.v where
  book x := N.west x r
  launch x := by
    rw [(h.here 0 x r).1]
    exact (N.model 0 x).experiment.base.1
  angle x := (h.here 0 x r).2.1
  velocity x := (h.here 0 x r).2.2

abbrev Label (R : ℕ) (p : ℕ → ℝ) := Σ J, Starts R p J × Starts R p J

abbrev Reader (R : ℕ) (p : ℕ → ℝ) := ∀ n, (Fin n → ℕ) → Label R p

def label (N : Assembly δ d C σ u S) (R : ℕ) (p : ℕ → ℝ)
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) (l : S) (J : ℕ) : Label R p :=
  ⟨J,opening (N.west l r) R p J,opening (N.east l t) R p J⟩

/-- From the completed lengths alone, learn the initial readings
of a prescribed pair of freely falling observers. The prefix to
be learned need not have a uniform length. -/
theorem Aligned.recognize (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) (hR : 1 < R) (hp : ∀ᶠ a in atTop, p a ≤ 3*log (Resolution.count a))
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) :
    ∃ F : Reader R p, ∀ᵐ x ∂volume.restrict S, ∃ hx : x ∈ S, let l : S := ⟨x,hx⟩
      ∃ J, Locked R p (u 0) C (Data.margin d) (Selection.record u x) J ∧
        (∀ᶠ n in atTop, F n (fun i => digit (Selection.record u x) i) = N.label R p r t l J) ∧
        ∃ D : Set ℝ, RightFull D ∧ ∀ ε ∈ D, ε ∈ N.changes l →
          opening (N.series l t ε) R p J = opening (N.east l t) R p J := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (lock hR (u 0) C hd hp)
  let E (z : Label R p) := Subtype.val '' {x : S |
    K ≤ z.1 ∧ Selection.record u x ∈ sheltered R z.1 ∧
      captions (N.west x r) R p z.1 = z.2.1.val ∧ captions (N.east x t) R p z.1 = z.2.2.val}
  have he (z) : MeasurableSet (E z) := by
    apply (MeasurableEmbedding.subtype_coe hm).measurableSet_image'
    refine (MeasurableSet.const _).inter (((Selection.measurable_record u).comp
      measurable_subtype_coe (sheltered_meas ..)).inter ?_)
    exact ((h.westBeam r).captions_meas R p z.1 (measurableSet_singleton _)).inter
      ((h.beam t).captions_meas R p z.1 (measurableSet_singleton _))
  have hx (z) : E z ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.2
  let H := Watch.restrict hf.fiber hs hm
  have ht : ∀ᵐ x ∂volume.restrict S, ∃ z, x ∈ E z := by
    filter_upwards [ae_restrict_mem hm,H.pull (eventually_sheltered hR)] with x hl hh
    obtain ⟨J,hJ,hJ'⟩ := ((eventually_ge_atTop K).and hh).exists
    exact ⟨N.label R p r t ⟨x,hl⟩ J,⟨x,hl⟩,⟨hJ,hJ',rfl,rfl⟩,rfl⟩
  have : Nonempty (Label R p) := by
    let s : Starts R p 0 := ⟨0,fun i => Fin.elim0 i⟩
    exact ⟨0,s,s⟩
  obtain ⟨W,q,hw,ha⟩ := refine_cells H E he hx ht
  have hl := learnt H (fun j => (hw j).1) (fun j => (hw j).2.trans (hx _)) ha
  refine ⟨fun _ L => q (learn (Selection.record u) W L),?_⟩
  filter_upwards [hl] with x hh
  obtain ⟨j,hj,⟨D,hD,h₀⟩,h₁⟩ := hh
  obtain ⟨y,⟨hk,h₂,h₃,h₄⟩,rfl⟩ := (hw j).2 hj
  refine ⟨y.2,(q j).1,hK _ hk _ h₂,?_,D,hD,?_⟩
  · filter_upwards [h₁] with n hn
    have hw : opening (N.west y r) R p (q j).1 = (q j).2.1 := Subtype.ext h₃
    have ht : opening (N.east y t) R p (q j).1 = (q j).2.2 := Subtype.ext h₄
    rw [hn]
    exact congrArg (Sigma.mk (q j).1) (Prod.ext hw.symm ht.symm)
  intro ε hε he
  obtain ⟨z,⟨_,_,_,hz⟩,h₅⟩ := (hw j).2 (h₀ ε hε)
  have : N.rate y ε = z := Subtype.ext ((N.rate_mem he).trans h₅.symm)
  change opening (N.east (N.rate y ε) t) R p _ = _
  rw [this]
  exact Subtype.ext (hz.trans h₄.symm)

end
end Tidal.Letter.Assembly
