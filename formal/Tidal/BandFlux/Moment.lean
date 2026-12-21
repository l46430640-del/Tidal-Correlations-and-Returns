import Tidal.BandFlux.Number
import Tidal.BandFlux.Exhaust

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


theorem nonzero (hv : v ∈ layer A C) {t : ℝ} (ht : t ∈ dates A N B v) :
    flow t (Generic.initial A v) 2 ≠ 0 := by
  obtain ⟨o,h₀,h⟩ := exists_orbit hv.2.2.1
  have ha : Active (flow t (Generic.initial A v)) := by
    rw [path h₀ h ht.1.le]
    exact active_chart h₀ ht.1.le
  intro hh
  simp [Active,Turn.State.j,ht.2.2.1,hh] at ha

theorem compare (hv : v ∈ layer A C) (hc : 1 ≤ C) (hn : 2*C ≤ N) :
    ((dates A N B v).encard : ℝ≥0∞) ≤
      count A atZero (portion N (2*C/N) (16*C*N*log N^3) B) v := by
  rw [total]
  apply ENat.toENNReal_mono
  refine encard_le_encard_of_injOn ?_ (injects _ _ _ _ fun _ ht => nonzero hv ht)
  intro t ht
  have hh := hv.2.2.2 t ht.1.le (by linarith [ht.2.1.1])
  exact ⟨range (by linarith) (by linarith) hn ht.2.1 hh ht.2.2.1 (nonzero hv ht) ht.2.2.2,
    hv.1,t,ht.1,(recover ht.2.2.1 (nonzero hv ht)).symm⟩

theorem overcount (A : ℝ) (hc : 1 ≤ C) (hn : 2*C ≤ N) (hm : MeasurableSet B) :
    (∫⁻ v, count A atZero (portion N (2*C/N) (16*C*N*log N^3) B) v) ≤
      ENNReal.ofReal (256*C^3*log N^3)*weight B := by
  have hN : 0 < N := by linarith
  have hC := one_pos.trans_le hc
  have hl := log_pos (show 1 < N by linarith)
  have he := estimate A hN (show 0 < 2*C/N by positivity)
    (show 0 < 16*C*N*log N^3 by positivity) hm
  rwa [show 4*N*(2*C/N)^2*(16*C*N*log N^3) = 256*C^3*log N^3 by field_simp; ring] at he

/-- A first-moment estimate, uniform even at zero. It requires just
the energy and twist bounds, with no lower speed at a crossing. -/
theorem moment (A : ℝ) (hc : 1 ≤ C) (hn : 2*C ≤ N) (hm : MeasurableSet B) :
    (∫⁻ v in layer A C, ((dates A N B v).encard : ℝ≥0∞)) ≤
      ENNReal.ofReal (256*C^3*log N^3)*weight B := by
  refine (setLIntegral_mono' (measurable_layer A hc) (fun v hv => compare hv hc hn)).trans
    ((setLIntegral_le_lintegral _ _).trans (overcount A hc hn hm))

end
end Tidal.BandFlux
