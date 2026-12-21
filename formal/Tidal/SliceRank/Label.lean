import Tidal.SliceRank.Exceptions
import Tidal.Replica.Region

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Circuit (wave)

theorem recover_turn (h : wave o t x = wave o t y) : Circuit.turn x = Circuit.turn y := by
  have hx : tilt (o.s t) x = tilt (o.s t) y := congrArg Complex.re h
  have hy : spin (o.s t) x = spin (o.s t) y := congrArg Complex.im h
  have hc : cone (o.s t) x = cone (o.s t) y := by
    apply inv_injective
    rw [← one_div,← one_div,cone_inverse,cone_inverse,hx]
  have hp := (cone_pos (o.s t) y).ne'
  rw [tilt,tilt,hc,div_left_inj' hp,sub_right_inj] at hx
  have hx' := mul_right_cancel₀ (cosh_pos (o.s t)).ne' hx
  rw [spin,spin,hc,div_left_inj' hp] at hy
  rw [Circuit.parts,Circuit.parts,hx',hy]

theorem labels {α : Type} [Nonempty α] {U : Set ℝ} {f : ℝ → ℝ} (l : ℝ → α)
    (hl : ∀ x ∈ U, ∀ y ∈ U, Circuit.turn (f x) = Circuit.turn (f y) → l x = l y)
    (o : Orbit) (t : ℝ) (B : Finset ℂ) :
    ∃ D : Finset α, D.card ≤ B.card ∧ ∀ x ∈ U, l x ∉ D → wave o t (f x) ∉ B := by
  have back (z : ℂ) : ∃ a : α, ∀ x ∈ U, wave o t (f x) = z → l x = a := by
    by_cases he : ∃ y ∈ U, wave o t (f y) = z
    · obtain ⟨y,hy,rfl⟩ := he
      exact ⟨l y,fun x hx h => hl x hx y hy (recover_turn h)⟩
    exact ⟨Classical.arbitrary α,fun x hx h => False.elim (he ⟨x,hx,h⟩)⟩
  choose X hX using back
  refine ⟨B.image X,Finset.card_image_le,fun x hx h h' => h ?_⟩
  exact Finset.mem_image.mpr ⟨_,h',(hX _ x hx rfl).symm⟩

open Replica Geometry
variable {g : Model} {r : Reference} {κ c T d : ℝ} {U : Set ℝ}

theorem cylinder {α : Type} [Nonempty α] (l : ℝ → α)
    (hl : ∀ x ∈ U, ∀ y ∈ U, Circuit.turn (r.angle x) = Circuit.turn (r.angle y) → l x = l y)
    (h : Cylinder g r d U) (hd : r.clock r.o.a ≤ d)
    (hu : IsOpen U) (ht : d < T) :
    ∃ D : Finset α, D.card ≤ 6 ∧ ∀ x ∈ U, l x ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (g.scalar q).re) (T,x),
        fderiv ℝ (fun q => (g.scalar q).im) (T,x)] := by
  have hi : strip d U ⊆ r.region g := by
    refine interior_maximal (fun z hz => ?_) (isOpen_Ioi.prod hu)
    exact ⟨hd.trans_lt hz.1,h _ hz.1 hz.2⟩
  have ha : r.o.a < r.time T := Reference.open_pull (r := r) (p := (T,0)) (hd.trans_lt ht)
  obtain ⟨B,hB,hb⟩ := exceptions ha
  obtain ⟨D,hD,hz⟩ := labels l hl r.o (r.time T) B
  refine ⟨D,hD.trans hB,fun x hx he => ?_⟩
  have ht' : r.clock r.o.a < (T,x).1 := hd.trans_lt ht
  have hv := Reference.push_pull ht'.le
  have hv' := Reference.independence (Reference.open_pull ht') (s := g)
    (by rw [hv]; exact hi ⟨ht,hx⟩) (hb _ (hz x hx he))
  rwa [hv] at hv'

end
end Tidal.SliceRank
