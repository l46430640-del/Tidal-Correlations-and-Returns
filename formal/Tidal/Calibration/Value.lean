import Tidal.Counting.Observe
import Tidal.Ranks.Bands
import Tidal.Watch.Ahead

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open BianchiIX

/-! The two calibrations and the asymptotic equality of the two
inferences, even when the reading approaches a pole. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ : ι → ℝ} {x : Core s.K} {h z : s.K}

theorem read_hit {q : s.K} {f : ι → ℝ} (hf : Read s f q) (hq : 1 < q) :
    Read s (fun i => Pencil.hit ((f i)^2)) (Pencil.hit (q^2)) := by
  have hd := sub_pos.mpr (one_lt_pow₀ hq (by decide : 2 ≠ 0))
  exact (((Read.ofNat s 27).mul ((hf.pow 2).pow 2)).neg).div
    ((Read.four s).mul (((hf.pow 2).sub (Read.one s)).pow 3)) (by positivity)

theorem read_era {q : s.K} {f : ι → ℝ} (hf : Read s f q) (hq : 1 < q) :
    Read s (fun i => Pencil.era ((f i)^2)) (Pencil.era (q^2)) := by
  have hd := sub_pos.mpr (one_lt_pow₀ hq (by decide : 2 ≠ 0))
  exact ((Read.ofNat s 27).mul (hf.pow 2)).div
    ((Read.four s).mul (((hf.pow 2).sub (Read.one s)).pow 3)) (by positivity)

theorem View.positive (p : View s a j x t θ h z)
    (he : ∀ᶠ i in s.u, finish (atPoint a t θ i)) :
    z ≠ 0 ∧ x.y h = x.last ∧ x.q < 2 ∧
    Read s (fun i => (S (atPoint a t θ i)).re) (Pencil.era (x.q^2)) := by
  have hz := p.nonzero (he.mono fun _ hi => .inr hi)
  rcases p.event (v := fun _ => 0) (.of_forall fun _ => by norm_num)
      hz (he.mono fun _ hi => hi.1) with ⟨_,_,hh⟩ | ⟨ha,hb,hc,_⟩
  · obtain ⟨_,hi,hf,_⟩ := (he.and hh).exists
    exact (pass_not_done hf hi).elim
  exact ⟨hz,ha,hb,hc⟩

theorem View.negative (p : View s a j x t θ h z)
    (he : ∀ᶠ i in s.u, passage (atPoint a t θ i)) :
    z ≠ 0 ∧ x.y h = x.first ∧
    Read s (fun i => (S (atPoint a t θ i)).re) (Pencil.hit (x.q^2)) := by
  have hz := p.nonzero (he.mono fun _ hi => .inl hi)
  rcases p.event (v := fun _ => 0) (.of_forall fun _ => by norm_num)
      hz (he.mono fun _ hi => hi.1) with ⟨ha,hb,_⟩ | ⟨_,_,_,hh⟩
  · exact ⟨hz,ha,hb⟩
  obtain ⟨_,hi,hf,_⟩ := (he.and hh).exists
  exact (pass_not_done hi hf).elim

theorem decode {q : s.K} {f : ι → ℝ} (hf : Read s f (Pencil.era (q^2)))
    (he : ∀ᶠ i in s.u, 1 < f i) {u : ι → ℝ} (hu : Read s u q)
    (hq : 1 < q) (hs : q < 2) : Read s (fun i => 1+Ranks.decode (f i)) q := by
  have hg := read_era hu hq
  have ht := (hf.eq_of_sub hg rfl).abs
  rw [abs_zero] at ht
  apply hu.adjust ht
  filter_upwards [he,(Read.one s).lt hu hq,hu.lt (Read.two s) hs] with i hi hl hr
  obtain ⟨hv,hh⟩ := Ranks.decoded hi
  have hc := Ranks.lipschitz hv (show u i-1 ∈ Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  rw [hh,Ranks.height,add_sub_cancel] at hc
  rw [show 1+Ranks.decode (f i)-u i = Ranks.decode (f i)-(u i-1) by ring]
  exact hc

end
end Tidal.Pulse
