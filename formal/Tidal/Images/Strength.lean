import Tidal.Images.Infinity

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


def strength (a : Train) (γ : ℝ → ℝ) (s : Side) (i : ℕ) :=
  let t := endpoint a i s
  Prism.intensity a.o t (γ t)

theorem real_part {z : ℂ} {y : ℝ} (hh : dist z (y:ℂ) < ε) : |z.re-y| < ε := by
  rw [dist_eq_norm_sub] at hh
  simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans_lt hh

theorem characteristic (ha : Controlled a C) (hr : Latitude.Accurate a r) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : Side, |Ranks.Kasner (s.target (Passage.Q a i)) -
      Ranks.Kasner (s.target (r i))| < ε := by
  filter_upwards [nearby ha hr hε] with i hi s
  rw [curve,curve,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hi
  cases s
  · exact real_part hi.1
  exact real_part hi.2.1

theorem intensity (ha : Controlled a C) (h : Transits.Path a.o γ δ) (hr : Latitude.Accurate a r)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : Side, |strength a γ s i - 8*Ranks.Kasner (s.target (r i))/27| < ε := by
  obtain ⟨K,_,hk⟩ := Prism.intensity_law a h.margin
  have he := (Panorama.tends a δ).const_mul K
  rw [mul_zero] at he
  filter_upwards [hk,Transits.tail a h.away,bands a,he.eventually_lt_const (half_pos hε),
    characteristic ha hr hε] with i hi ht hb he' hc s
  have hu := (hi _ _ (ht _ (edge hb s).1.arc) (Panorama.crossing a i) s).trans_lt he'
  rw [parameter_eq] at hu
  dsimp only [strength]
  rw [abs_lt] at hu ⊢
  constructor <;> linarith only [hu,abs_lt.mp (hc s),hε]

theorem strong {q y z : ℝ} (hq : q ∈ Icc (5/2:ℝ) 3)
    (hy : |y-8*Ranks.Kasner q/27| < 1/1000)
    (hz : |z-8*Ranks.Kasner (q-1)/27| < 1/1000) :
    13/100 < y ∧ 1/5 < z := by
  obtain ⟨⟨h₁,_⟩,h₂,_⟩ := Ranks.margins hq
  norm_num [Ranks.Kasner] at h₁ h₂ hy hz
  constructor <;> linarith only [h₁,h₂,(abs_lt.mp hy).1,(abs_lt.mp hz).1]

theorem visible (ha : Controlled a C) (h : Transits.Path a.o γ δ) (hr : Latitude.Accurate a r) :
    ∀ᶠ i in atTop, r i ∈ Icc (5/2:ℝ) 3 →
      (triple a γ i).1.re ∈ Ioo (44/100:ℝ) (56/100) ∧
      (triple a γ i).2.1.re ∈ Ioo (70/100:ℝ) (89/100) ∧
      13/100 < strength a γ .incoming i ∧ 1/5 < strength a γ .outgoing i := by
  have he : (0:ℝ) < 1/1000 := by norm_num
  filter_upwards [synchronous ha h hr he,intensity ha h hr he] with i hi ht hq
  rw [curve,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hi
  obtain ⟨hl,hu⟩ := Ranks.bands hq (real_part hi.1).le (real_part hi.2.1).le
  exact ⟨hl,hu,strong hq (ht .incoming) (ht .outgoing)⟩

end
end Tidal.Images
