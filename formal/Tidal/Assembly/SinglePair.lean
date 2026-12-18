import Tidal.Assembly.Trained
import Tidal.Assembly.Retention

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Bell (price)
open scoped ENNReal Classical

variable {δ d C σ α ε : ℝ} {u : Flux.Base} {S : Set ℝ} {l : S}
  {N : Assembly δ d C σ u S} {R w : ℕ} {p : ℕ → ℝ}

/-- Transfer upper outer density without measurability of the decision. -/
theorem keeps_bound {P Q : ℝ → Prop} (ha : 0 ≤ α)
    (hp : ∀ β > α, ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (Ioo 0 r ∩ {ε | P ε}ᶜ) ≤ ENNReal.ofReal (β*r))
    {D : Set ℝ} (hd : RightFull D) (h : ∀ᶠ ε in 𝓝[>] 0, ε ∈ D → P ε → Q ε) :
    ∀ β > α, ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (Ioo 0 r ∩ {ε | Q ε}ᶜ) ≤ ENNReal.ofReal (β*r) := by
  intro β hβ
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hβ
  obtain ⟨t,ht,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have h₁ := ha.trans_lt hγ
  have h₂ := sub_pos.mpr hγ'
  filter_upwards [self_mem_nhdsWithin,hp γ hγ,hd.eventually_le_const h₂,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr hf he hs
  have hr' : 0 < r := hr
  have h₃ : volume (Ioo 0 r ∩ Dᶜ) ≤ ENNReal.ofReal ((β-γ)*r) := by
    have ht : volume (Ioo 0 r ∩ Dᶜ) ≠ ∞ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr').mp he)
  rw [show β*r = γ*r+(β-γ)*r by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add hf h₃))
  rintro ε ⟨hi,hx⟩
  by_cases hy : ε ∈ D
  · exact .inl ⟨hi,fun hp => hx (hu ⟨hi.1,hi.2.trans hs⟩ hy hp)⟩
  exact .inr ⟨hi,hy⟩

/-- A single prescribed launch pair suffices. Even agreement on one
choice of axes, shear and marks is counted as a success here. -/
def atPair (N : Assembly δ d C σ u S) (R w : ℕ) (r : Rider (Data.first d))
    (t : Rider (Data.second d)) (α : ℝ) :=
  {c : ℝ | ∃ b, ∃ P : Recorder R (price c b), ∀ᵐ x ∂volume.restrict S,
    ∃ hx : x ∈ S, ∀ β > α, ∀ᶠ y in 𝓝[>] (0:ℝ), volume (Ioo 0 y ∩
      {ε | N.anyHit P w ⟨x,hx⟩ r t ε}ᶜ) ≤ ENNReal.ofReal (β*y)}

theorem at_pair (r : Rider (Data.first d)) (t : Rider (Data.second d)) :
    N.archived R w id α ⊆ N.atPair R w r t α := by
  rintro c ⟨b,P,hP⟩
  refine ⟨b,P,?_⟩
  filter_upwards [hP] with x h
  obtain ⟨hx,he⟩ := h
  refine ⟨hx,fun β hβ => ?_⟩
  filter_upwards [he β hβ] with y hy
  refine (measure_mono ?_).trans hy
  rintro ε ⟨hh,hg⟩
  refine ⟨hh,fun hv => hg ⟨hv.1,hv.2.1,?_⟩⟩
  let i : ℕ → Scan.Cut := fun _ => .late
  exact fun ht => ht.2.2 0 (Axes.standard _) (Axes.standard _) i i
    (hv.2.2 0 r t (Axes.standard _) (Axes.standard _) i i)

theorem Simulation.subset (h : N.Simulation) (hR : 1 < R) (ha : 0 ≤ α)
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) :
    N.atPair R w r t α ⊆ N.feasible R w α := by
  rintro c ⟨b,P,hP⟩
  obtain ⟨Q,hQ⟩ := h R hR c b (price c b) (.of_forall fun _ => le_rfl) r t
  refine ⟨offset b,Q P,?_⟩
  filter_upwards [hP,hQ] with x hx hy
  obtain ⟨hx,hp⟩ := hx
  obtain ⟨_,D,hd,hh⟩ := hy
  exact ⟨hx,keeps_bound ha hp hd (hh w P)⟩

end
end Tidal.Letter.Assembly
