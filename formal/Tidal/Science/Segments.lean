import Tidal.Motion.Segment
import Tidal.Scan.Prefix

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Tidal.Frame Particle Tides Vacuum
open scoped Classical

variable {g : Weaver.Metric} {A B x y : ℝ} {N : ℕ} {a : Velocity}
  {S X Y Z σ : ℝ → ℝ} {w : ℝ → Velocity}

/-- The two cuts use the same data in every orthonormal tetrad. -/
theorem Agrees.measured (g : Weaver.Metric) (p : Weaver.Point) {e : Axis → Boost.Four}
    (ho : Gauge.Ortho e) (ha : a.unit) :
    Agrees (special (Gauge.measured g p e)) (special (reading g p a)) := by
  rw [(Gauge.observer g p ho ha).1]
  exact ⟨(Gauge.coordinates ho _).1,Gauge.crossing ho _⟩

/-- An actual finite signal in elapsed proper time. -/
def Record (g : Weaver.Metric) (A B x : ℝ) (N : ℕ) (y : ℝ) (a : Velocity) :=
  ∃ (L : ℝ) (T θ τ : ℝ → ℝ) (v : ℝ → Velocity) (R : ℝ → ℂ),
    0 < L ∧ T 0 = A ∧ T L = B ∧ θ 0 = y ∧ v 0 = a ∧ τ 0 = 0 ∧
    StrictMonoOn τ (Icc 0 L) ∧
    (∀ X Y : ℝ, ∃ ξ η, ξ 0 = X ∧ η 0 = Y ∧ ∀ t ∈ Icc 0 L, FallAt g T ξ η θ τ v t) ∧
    (∀ t ∈ Icc 0 L, R (τ t) = special (measurement g T θ v t)) ∧
    (∃ E ∈ Ioo 0 L, (∀ t ∈ Icc 0 E, Matrix.trace (measurement g T θ v t ^ 2) ≠ 0) ∧
      ∀ U, (∀ t ∈ Ico 0 E, Agrees (U (τ t)) (R (τ t))) → Decoded U x N) ∧ Decoded R x N

theorem Observed.record (h : Observed g A B x N y a) : Record g A B x N y a := by
  obtain ⟨E,L,T,θ,τ,v,m,hT,hθ,hv,hτ,he,hL,_,hs,hp,hreg,h⟩ := h
  let F := fun t => special (measurement g T θ v t)
  let R := F ∘ Function.invFunOn τ (Icc 0 L)
  have hr : ∀ t ∈ Icc 0 L, R (τ t) = F t :=
    fun _ ht => congrArg F (hs.injOn.leftInvOn_invFunOn ht)
  have hc : ContinuousOn τ (Icc 0 E) := by
    obtain ⟨_,_,_,_,ha⟩ := hp 0 0
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,hd,_⟩ := ha t (Icc_subset_Icc_right he.le ht)
    exact hd.continuousAt.continuousWithinAt
  have hu : ∀ U, (∀ t ∈ Ico 0 E, Agrees (U (τ t)) (R (τ t))) → Decoded U x N := by
    intro U hU
    apply h.decoded hτ hc (hs.mono (Icc_subset_Icc_right he.le))
    intro t ht
    rw [← show R (τ t) = special (measurement g T θ v t) from
      hr _ (Icc_subset_Icc_right he.le (Ico_subset_Icc_self ht))]
    exact hU t ht
  have he' := (h.inside N le_rfl).1.trans (h.inside N le_rfl).2
  exact ⟨L,T,θ,τ,v,R,he'.trans he,hT,hL,hθ,hv,hτ,hs,hp,hr,⟨E,⟨he',he⟩,hreg,hu⟩,
    hu R (fun _ _ => Agrees.self _)⟩

/-- Every finite trajectory that reaches the common area slice yields
these data. The signal can be arbitrary from that slice onwards. -/
def Universal (g : Weaver.Metric) (A B x : ℝ) (N : ℕ) (y : ℝ) (a : Velocity) :=
  ∀ L > 0, ∀ S X Y Z σ w, S 0 = A → B ≤ S L → Z 0 = y → w 0 = a →
    (∀ t ∈ Icc 0 L, FallAt g S X Y Z σ w t) →
    ∀ R : ℝ → ℂ, (∀ t ∈ Ico 0 L,
      Agrees (R (σ t-σ 0)) (special (measurement g S Z w t))) → Decoded R x N

theorem Observed.universal (h : Observed g A B x N y a) (hg : Weaver.Cylinder g) :
    Universal g A B x N y a := by
  intro D hD S X Y Z σ w hS hB hZ hw hk R hr
  obtain ⟨E,L,T,θ,τ,v,m,hT,hθ,hv,hτ,he,hL,ht,hs,hp,_,h⟩ := h
  obtain ⟨ξ,η,hξ,hη,ha⟩ := hp (X 0) (Y 0)
  have hc : ContinuousOn τ (Icc 0 E) := by
    intro t hu
    obtain ⟨_,_,_,_,_,_,_,_,_,hd,_⟩ := ha t (Icc_subset_Icc_right he.le hu)
    exact hd.continuousAt.continuousWithinAt
  apply h.decoded hτ hc (hs.mono (Icc_subset_Icc_right he.le))
  intro t hu
  obtain ⟨u,hu',h₁,h₂,h₃,h₄⟩ := Motion.segment hg ha ht hk (hT.trans hS.symm)
    hξ hη (hθ.trans hZ.symm) (hv.trans hw.symm) hD (hL.trans_le hB) t (Ico_subset_Ico_right he.le hu)
  rw [hτ,sub_zero] at h₃
  rw [h₃,measurement,h₁,h₂,h₄]
  exact hr u hu'

end
end Tidal.Finite

namespace Tidal.Letter

/-- For every prescribed prefix there is a single final area, independent
of the sign and size of the small perturbation and of all observer data. -/
theorem Family.segments {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}
    (p : Family δ d C σ l c u D) (N : ℕ) :
    ∃ B > u 0, ∃ r > 0, ∀ ε : ℝ, |ε| < r → ∀ y ∈ Data.second d, ∀ v : Particle.Velocity,
      v.unit → let g := (p.world ε).g
        Finite.Record g (u 0) B (Selection.record u l) N y v ∧
        Finite.Universal g (u 0) B (Selection.record u l) N y v := by
  obtain ⟨B,hB,r,hr,h⟩ := p.prefixes N
  refine ⟨B,hB,r,hr,fun ε hε y hy v hv => ?_⟩
  have he := h ε hε y hy v hv
  exact ⟨he.record,he.universal (p.world ε).regular⟩

end Tidal.Letter
