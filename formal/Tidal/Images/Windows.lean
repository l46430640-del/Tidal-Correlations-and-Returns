import Tidal.Images.Curve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

open Turn Tidal.Frame Tidal.Data Pulse Tides Residue Passage Panorama
open Zoom (Side)
variable {γ : ℝ → ℝ} {δ t : ℝ} {p : ℕ → ℕ}

theorem endpoints (h : Transits.Path a.o γ δ) (hu : 1 < u) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ s : Side, (s = .incoming ∨ u ≤ Q a i) →
      ‖sensor a γ s i - (Ranks.Kasner (s.target (Q a i)):ℂ)‖ ≤ C*Panorama.tolerance a i δ := by
  let d := min 1 ((u-1)^2/(1+u^2))
  have hd : 0 < d := by have := sub_pos.mpr hu; unfold d; positivity
  obtain ⟨C,_,_,_,he⟩ := Prism.readings a h.margin hd
  refine ⟨C,?_⟩
  filter_upwards [he,Transits.tail a h.away,bands a] with i hi hh hb s hs
  have hg : d ≤ Prism.gap s (ratio a i) := by
    cases s
    · exact (min_le_left ..).trans (Replica.entrance (one a i))
    rw [← parameter_eq] at hs
    exact (min_le_right ..).trans (Replica.departure (one a i) hu (hs.resolve_left (by simp)))
  have hl := (hi _ _ (hh _ (edge hb s).1.arc) (Panorama.crossing a i) s hg).1
  rw [parameter_eq] at hl
  exact hl

theorem windows (h : Transits.Path a.o γ δ) (hx : 1 < x)
    (hp : Tendsto p atTop atTop) (ht : Tendsto (Q a ∘ p) atTop (𝓝 x)) (s : Side) :
    Tendsto (sensor a γ s ∘ p) atTop (𝓝 (↑(Ranks.Kasner (s.target x)) : ℂ)) := by
  obtain ⟨u,hu,hv⟩ := exists_between hx
  obtain ⟨C,hC⟩ := endpoints h hu
  have hh := ((Panorama.tends a δ).comp hp).const_mul C
  rw [mul_zero] at hh
  have hs : Tendsto (fun i => s.target (Q a (p i))) atTop (𝓝 (s.target x)) := by
    cases s
    · exact ht
    exact ht.sub_const 1
  have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (kasner.continuousAt.tendsto.comp hs)
  have he : Tendsto (fun i => sensor a γ s (p i) - (Ranks.Kasner (s.target (Q a (p i))):ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [hp.eventually hC,ht.eventually_const_lt hv] with i hi he
    exact hi _ (Or.inr he.le)
  have hh' := he.add hb
  rw [zero_add] at hh'
  exact hh'.congr fun _ => sub_add_cancel ..

end
end Tidal.Images
