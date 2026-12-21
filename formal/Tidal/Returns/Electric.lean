import Tidal.Returns.Merge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

open Chronicles Records
variable {J B : Set ℝ} {X M : Bool → ℝ}

variable {a : Shadow.Train}

theorem interleaves (hs : Generic.Survey r.o C) (h : ∀ i, Normal s r (X i))
    (hp : ∀ i, Latitude.Pole i (r.angle (X i))) (hm : ∀ i, 0 < M i) :
    (∃ d a z N, Origin r.o C d a z N ∧ Interleaves s X M a) ∧
      Chronicles.Rates (either s X M) (combined s X M) log ∧
      GaussRecord (either s X M) (combined s X M) := by
  obtain ⟨⟨d,a,z,N,he,ha⟩,hr,hg⟩ := polar hs
    (A := r.angle ∘ X) (L := threshold r ∘ M) hp
    (fun i => div_pos (hm i) (exp_pos _))
  exact ⟨⟨d,a,z,N,he,alternate h ha⟩,rates (match_pair h M) hr (scale r),
    gauss (match_pair h M) hg⟩

theorem Interleaves.precise (h : Interleaves s X M a) :
    ∀ᶠ T in atTop, ∃ k : ℕ, ∃ f R : ℕ → ℝ, Ordered (either s X M ∩ Ici T) f ∧
      (∀ i c, f i ∈ uphill s (X c) (M c) ↔ c = Polarity.side (Latitude.position a k) i) ∧
      (∀ i, combined s X M (f i) = R (k+i)) ∧ Latitude.Precise a R := by
  filter_upwards [h] with T ht
  obtain ⟨k,f,hf,hs,hp⟩ := ht
  refine ⟨k,f,(fun i => combined s X M (f (i-k))),hf,hs,fun i => by simp,fun b hb => ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat k).eventually (hp b hb),eventually_ge_atTop k]
    with i hi hi'
  rwa [Nat.add_sub_of_le hi'] at hi

theorem windows (hs : Generic.Survey r.o C) (h : ∀ i, Normal s r (X i))
    (hp : ∀ i, Latitude.Pole i (r.angle (X i))) (hm : ∀ i, 0 < M i) :
    ∃ L H : ℝ → ℝ, Dates (either s X M) L H ∧ ∀ ψ ε,
      Copies s r ψ → Transits.Path r.o (r.line ψ) ε →
        Profile s ψ (either s X M) (combined s X M) L H := by
  obtain ⟨L,H,h₁,h₂,h₃⟩ := polar_windows hs (A := r.angle ∘ X) (L := threshold r ∘ M)
    hp (fun i => div_pos (hm i) (exp_pos _))
  have d : Dates _ L H := ⟨h₁,h₂⟩
  refine ⟨_,_,d.lifted (match_pair h M),fun ψ ε hc hj => ?_⟩
  exact profile (match_pair h M) hc d (h₃ _ _ hj).1 (h₃ _ _ hj).2

end
end Tidal.Returns
