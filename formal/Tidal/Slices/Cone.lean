import Tidal.Slices.Uniform
import Tidal.LongCurve.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


open BianchiIX

theorem common_ae : ∀ᵐ x ∂volume, Active x → ∃ C, 1 ≤ C ∧ Common x C := by
  have hg : ∀ᵐ z ∂Tidal.phase, Standard (gaussMap z) :=
    volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
      (measurePreserving_gaussMap.quasiMeasurePreserving.ae
        (gaussMeasure_absolutelyContinuous.ae_le Generic.standard))
  filter_upwards [LongWave.phase_transfer (visit_ae.and hg),
    ae_all_iff.mpr fun C : ℕ => hits_ae (Generic.populated C),
    ae 20 typical_ae,ae_all_iff.mpr fun C : ℕ => ae_all_iff.mpr fun D : ℕ =>
      hits_ae (present C D)] with x h₀ h₁ h₂ h₃ ha
  obtain ⟨C,hC,hr⟩ := Generic.often ha (h₀ ha)
    (fun c t ht => h₁ c t (zero_le_one.trans ht))
  obtain ⟨D,hD⟩ := future ha h₂
  exact ⟨2*C,by linarith,common hC hr hD (h₃ C D)⟩

def Universal (x : State) := ∀ s : ℝ, ∃ C, 1 ≤ C ∧ Recurs (shift s x) C

theorem Universal.translate (h : Universal x) (s : ℝ) : Universal (shift s x) := by
  intro t
  rw [add]
  exact h _

theorem Universal.of_later (h : Universal (flow t x)) (ht : 0 ≤ t) : Universal x := by
  intro s
  obtain ⟨C,hC,hr⟩ := h s
  refine ⟨C,hC,LongCurve.earlier (s := t/exp (-s)) ?_ (by positivity)⟩
  rwa [action _ (by positivity),mul_div_cancel₀ _ (exp_pos _).ne']

theorem universal : ∀ᵐ x ∂volume, Active x → Universal x := by
  filter_upwards [ae_all_iff.mpr fun k : ℤ => ae k common_ae] with x hx ha s
  obtain ⟨C,hC,h⟩ := hx ⌊s⌋ (active ha _)
  have hf := h.recurrence (s := s-⌊s⌋) ⟨sub_nonneg.mpr (Int.floor_le s),
    by linarith [Int.lt_floor_add_one s]⟩
  rw [add,sub_add_cancel] at hf
  exact ⟨C,hC,hf⟩

theorem crossing : ∀ᵐ v : Screen ∂volume, v 1 ≠ 0 → Universal (Areal.crossing v) := by
  filter_upwards [Flux.slice 1 0 universal one_pos] with v hv hp
  have he : fill 1 0 v = Areal.crossing v := by ext i; fin_cases i <;> rfl
  rw [he] at hv
  have ha : Active (Areal.crossing v) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
  obtain ⟨o,h₀,h⟩ := exists_orbit ha
  obtain ⟨s,hs,hr⟩ := hv hp
  have hh : Active (flow s (Areal.crossing v)) := by
    rw [path h₀ h hs.1.le]
    exact active_chart h₀ hs.1.le
  exact (hr hh).of_later hs.1.le

end
end Tidal.Slices
