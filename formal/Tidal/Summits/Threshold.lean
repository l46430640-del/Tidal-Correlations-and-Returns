import Tidal.Summits.Precision

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

open Panorama

theorem reads (h : Peak a i t θ) :
    1 < decode true a.o t θ ∧
    Passage.magnetic (decode true a.o t θ) = Optics.balance (Surge.observation a.o t θ) := by
  have hp := Surge.peak_balance h.active h.tilt_zero
  have hr := (normal_eq h).1
  have he : decode true a.o t θ = parameter (normal a.o t θ) := rfl
  rw [he]
  refine ⟨(shape hr).ordered,?_⟩
  have hs := normalized hr
  have hb : mag (normal a.o t θ) = _ := (normal_eq h).2.trans hp.2.symm
  have hv := zero_lt_one.trans (shape hr).ordered
  rw [← hb,Passage.magnetic,mag]
  field_simp at hs ⊢
  linarith only [congrArg (·^2) hs]

theorem below (hu : 1 < u) (hv : 1 < v) :
    Passage.magnetic u < (v+1+1/v)/3 ↔ u^2 < v := by
  have hp := zero_lt_one.trans hu
  have hq := zero_lt_one.trans hv
  have hx := one_lt_pow₀ hu (by decide : 2 ≠ 0)
  have hh := sub_pos.mpr (hv.trans_le (le_mul_of_one_le_right hq.le hx.le))
  rw [← sub_pos,Passage.magnetic,← sub_pos (a := v) (b := u^2),
    show (v+1+1/v)/3-(u^2+1+(1/u)^2)/3 =
      (v-u^2)*(v*u^2-1)/(3*v*u^2) by field_simp; ring,
    div_pos_iff_of_pos_right (by positivity),mul_pos_iff_of_pos_right hh]

theorem thresholds (h : Peak a i t θ) :
    (Optics.balance (Surge.observation a.o t θ) < 7/4 ↔ decode true a.o t θ < 2) ∧
    (Optics.balance (Surge.observation a.o t θ) < 7/6 ↔ decode true a.o t θ ^ 2 < 2) := by
  obtain ⟨hh,he⟩ := reads h
  rw [← he,show (7:ℝ)/4 = (2^2+1+1/2^2)/3 by norm_num,
    show (7:ℝ)/6 = (2+1+1/2)/3 by norm_num,below hh (by norm_num : (1:ℝ)<2^2),
    below hh one_lt_two,sq_lt_sq₀ (zero_lt_one.trans hh).le two_pos.le]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem test {V : ℕ → ℝ} (ha : Controlled a C) (h : Latitude.Accurate a V) :
    ∀ᶠ i in atTop,
      (V i < 2 ↔ q a.r i < 2) ∧ (V i^2 < 2 ↔ (q a.r i)^2 < 2) ∧
      (V i < 2 ↔ 1/2 < a.r i) ∧ (V i^2 < 2 ↔ Flux.cutLevel < a.r i) := by
  apply ultra
  intro u hu
  have e := Latitude.initial ha u hu
  obtain ⟨_,m⟩ := e.base
  have hx := m.shadow e
  have hr := h.read hu e (n := 0) hx
  filter_upwards [Pulse.compare hr (Read.two _) m.threshold,
    Pulse.compare hx (Read.two _) m.threshold,
    Pulse.compare (hr.pow 2) (Read.two _) m.level,
    Pulse.compare (hx.pow 2) (Read.two _) m.level,m.live,m.high] with i a b c d e f
  exact ⟨a.trans b.symm,c.trans d.symm,a.trans e.symm,c.trans f.symm⟩

theorem decisions (ha : Controlled a C) (hθ : sin θ ≠ 0) :
    ∀ᶠ i in atTop, let R := Optics.balance (Surge.observation a.o (sample a θ i) θ)
      (R < 7/4 ↔ q a.r i < 2) ∧ (R < 7/6 ↔ (q a.r i)^2 < 2) := by
  filter_upwards [test ha (accurate ha hθ true).accurate,peak_sample a hθ] with i hi hh
  exact ⟨(thresholds hh).1.trans hi.1,(thresholds hh).2.trans hi.2.1⟩

end
end Tidal.Summits
