import Tidal.KasnerChart.Differential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

def unchart (h : Branch s.P s.g) (α β : ℝ) (p : Space) : Space :=
  (timeAt h p.1,recover s α β p.2)

theorem bijective (h : Branch s.P s.g) (r : Roots s.g α β) :
    Set.BijOn (chart s α β) univ (Ioi 0 ×ˢ univ) ∧
      Set.InvOn (chart s α β) (unchart h α β) (Ioi 0 ×ˢ univ) univ := by
  have hl : Function.LeftInverse (unchart h α β) (chart s α β) := by
    intro p
    exact Prod.ext (time_left h p.1) (left r p.2)
  have hr : ∀ p ∈ Ioi 0 ×ˢ (univ : Set Marked.Vector), chart s α β (unchart h α β p) = p :=
    fun p hp => Prod.ext (time_right h hp.1) (right r p.2)
  exact ⟨⟨fun p _ => ⟨remain_pos h p.1,trivial⟩,hl.injective.injOn,
    fun p hp => ⟨_,trivial,hr p hp⟩⟩,hr,fun p _ => hl p⟩

/-- Exact Kasner form on the universal cover, with no restriction on
the smooth periodic initial connections. The original circle acts by
a fixed translation in the new coordinates. -/
theorem complete (h : Branch s.P s.g) :
    ∃ α β, Roots s.g α β ∧ 1 < parameter s.g β ∧ parameter s.g β = √(α/β) ∧
    ContDiff ℝ ∞ (chart s α β) ∧
    ContDiffOn ℝ ∞ (unchart h α β) (Ioi 0 ×ˢ univ) ∧
    Set.BijOn (chart s α β) univ (Ioi 0 ×ˢ univ) ∧
    Set.InvOn (chart s α β) (unchart h α β) (Ioi 0 ×ˢ univ) univ ∧
    (∀ t x, Replica.left s x t = remain s t ∧ remain s t * s.theta (t,x) = 1) ∧
    (∀ p : Space, ∀ v w, s.metric (p.1,p.2 2) v w =
      kasner s α β (chart s α β p).1 (fderiv ℝ (chart s α β) p (direction v))
        (fderiv ℝ (chart s α β) p (direction w))) ∧
    (∀ z a b, straighten s α β (z+![a,b,s.P]) =
      straighten s α β z+straighten s α β ![a,b,s.P]) := by
  obtain ⟨a,b,r⟩ := h.roots
  obtain ⟨hp,he,_⟩ := Homogeneous.shape h r
  exact ⟨a,b,r,hp,he,((smooth_time h).comp contDiff_fst).prodMk
      ((smooth s a b).1.comp contDiff_snd),
    ((smooth_inverse h).comp contDiffOn_fst (fun _ hp => hp.1)).prodMk
      (((smooth s a b).2.comp contDiff_snd).contDiffOn),
    (bijective h r).1,(bijective h r).2,fun t x => ⟨clock h t x,reciprocal h t x⟩,
    pullback h r,deck s a b⟩

end
end Tidal.KasnerChart
