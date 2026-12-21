import Tidal.Prism.LimitPower

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}


open Optics Precision
open scoped Matrix
variable {M N : Mat} {H β : ℝ}


theorem approaching (ht : o.a ≤ t) (hx : 1 < x) (s : Side)
    (hm : Twin (Scales o t θ) (Theta o t θ) (Weyl o t θ)
      (major x) (1/x) (s.sign*radius x) ↑(s.sign:ℝ) ε)
    (hε : 81*ε^2 ≤ gap s x) :
    let W := observation o t θ
    Readings (special W) (Optics.balance W) x (6000*(3*ε+(3*ε)^2/(4*gap s x)))
      (9*ε^2/(2*gap s x)) s := by
  obtain ⟨c,b,hu,hb⟩ := hm.basis
  obtain ⟨hp,hl,hg⟩ := size_bounds hx s
  obtain ⟨hw,hi,hc⟩ := limit_power hx s hu
  have he : 0 ≤ ε := (norm_nonneg _).trans (hb 0 0).1
  have hr : 6*(3*ε) ≤ size s x := by nlinarith
  obtain ⟨ha,hd⟩ := small_trace hp hl hw hi hc
    (N := Weyl o t θ) (weight_error fun i j => (hb i j).1) hr
  have hf := gap_pos hx s
  refine ⟨?_,strength ht hf ?_ (magnetic_bound s hm)⟩
  · rw [Weyl,units (Complex.ofReal_ne_zero.mpr (factor_pos ht θ).ne'),
      model,zero_model hx s hu] at hd
    have hq := (le_div_iff₀ (by positivity : 0 < size s x^2)).mpr hd
    rw [show 6000*(3*ε)*(size s x^2+3*ε)/size s x^2 =
      6000*(3*ε+(3*ε)^2/size s x^2) by field_simp] at hq
    exact hq.trans (by gcongr)
  · rw [tsq,read_wave ht]
    exact le_trans (by linarith only [hg] : 2*gap s x ≤ size s x^2/2) ha

theorem approaching_all (a : Train) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ θ x : ℝ, δ ≤ |sin θ| →
      Estimate a i x → ∀ s : Side, let ε := C*Panorama.tolerance a i δ
      81*ε^2 ≤ gap s x →
      let W := observation a.o (endpoint a i s) θ
      Readings (special W) (Optics.balance W) x
        (6000*(3*ε+(3*ε)^2/(4*gap s x))) (9*ε^2/(2*gap s x)) s := by
  obtain ⟨C,hC,hh⟩ := windows a hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,bands a] with i hi hb θ x hθ hx s
  exact approaching (edge hb s).1.active hx.large s (hi _ _ hθ hx s)

end
end Tidal.Prism
