import Tidal.Prism.Flat

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

variable {C K : ℝ}

theorem margin (h : Controlled a C) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∀ᶠ i in atTop, ∀ x, Estimate a i x → ∀ s, K*Panorama.tolerance a i δ ≤ gap s x := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (decay h hδ hK),
    eventually_gt_atTop 0] with i he hi x hx s
  obtain _ | i := i
  · omega
  have hh := clearance h hx s
  change 2*(K*Panorama.tolerance a (i+1) δ+30*err a (i+1))*a.T i^6 < 1 at he
  have hg := lt_of_mul_lt_mul_right (he.trans_le hh) (by positivity : 0 ≤ a.T i^6)
  linarith

theorem final_error {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g) (hm : e ≤ g) :
    6000*(3*e+(3*e)^2/(4*g)) ≤ 32000*e ∧ 9*e^2/(2*g) ≤ 32000*e := by
  have ht : (3*e)^2/(4*g) ≤ 9*e/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- A single error bound for both windows, without a fixed distance
from the outgoing flat point or a restriction on the size of q. -/
theorem departure (h : Controlled a C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ θ x : ℝ,
      δ ≤ |sin θ| → Estimate a i x → ∀ s : Side,
      let W := Surge.observation a.o (endpoint a i s) θ
      Readings (special W) (Optics.balance W) x (K*Panorama.tolerance a i δ) (K*Panorama.tolerance a i δ) s := by
  obtain ⟨M,hM,hh⟩ := approaching_all a hδ
  have hp := zero_lt_one.trans_le hM
  have hm := (Panorama.tends a δ).const_mul M
  rw [mul_zero] at hm
  refine ⟨32000*M,by positivity,?_⟩
  filter_upwards [hh,margin h hδ hp.le,hm.eventually_le_const (by norm_num : (0:ℝ) < 1/81)]
    with i hi hw hv θ x hθ hx s
  have he := mul_nonneg hp.le (noise_pos a i hδ).le
  have hd := hw x hx s
  have hu := final_error he (gap_pos hx.large s) hd
  have hk := hi θ x hθ hx s
    (show 81*(M*Panorama.tolerance a i δ)^2 ≤ gap s x by nlinarith)
  rw [mul_assoc]
  exact ⟨hk.1.trans hu.1,hk.2.1,hk.2.2.trans hu.2⟩

end
end Tidal.Prism
