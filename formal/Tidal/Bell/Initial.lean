import Tidal.Bell.Crossings
import Tidal.Bell.Memory

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open scoped Classical

variable {C p : ℝ} {u : Flux.Base} {v : Particle.Velocity} {S : Set ℝ}

/-- For a countable readout, almost every parameter has a full set
of positive increments reproducing the very same value. -/
theorem repeated {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hS : MeasurableSet S) {F : S → ι} (hf : Measurable F) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ D : Set ℝ, RightFull D ∧
      ∀ ε ∈ D, ∀ y : S, (y:ℝ) = l+ε → F y = F ⟨l,hl⟩ := by
  let E (i : ι) := Subtype.val '' (F ⁻¹' {i})
  have he (i : ι) : MeasurableSet (E i) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image' (hf (measurableSet_singleton i))
  have ha (i) := (ae_restrict_iff' (he i)).mp
    (right_fibres (he i) (P := fun _ _ => True)
      (.of_forall fun _ => .of_forall fun _ => trivial))
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (ae_all_iff.mpr ha)] with l hl ht
  let x : S := ⟨l,hl⟩
  obtain ⟨_,D,_,_,hd,hD⟩ := ht (F x) ⟨x,rfl,rfl⟩
  refine ⟨hl,D,hd,?_⟩
  intro ε hε y hy
  obtain ⟨a,hf,he⟩ := (hD ε hε).1
  rwa [show y = a from Subtype.ext (hy.trans he.symm)]

def captions {A C x : ℝ} (b : Letter.Logbook A C x) (R : ℕ) (q : ℕ → ℝ) (J : ℕ) :
    Film R q J := fun a => shown R _ (b.reading a)

theorem Beam.captions_meas (b : Beam u C S p v) (R : ℕ) (q : ℕ → ℝ) (J : ℕ) :
    Measurable (fun l => captions (b.book l) R q J) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun i => ?_
  have h := (b.measurable_reading a).const_mul ((R:ℝ)^i.val)
  exact h.floor.prodMk ((h.add_const (1/2:ℝ)).floor)

theorem Beam.initial (b : Beam u C S p v) (hS : MeasurableSet S)
    (R : ℕ) (q : ℕ → ℝ) (J : ℕ) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ D : Set ℝ, RightFull D ∧
      ∀ ε ∈ D, ∀ y : S, (y:ℝ) = l+ε →
        captions (b.book y) R q J = captions (b.book ⟨l,hl⟩) R q J :=
  repeated hS (b.captions_meas R q J)

end
end Tidal.Bell
