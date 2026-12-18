import Tidal.Guard.Window

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {l : Filter ι} {b : Train}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ}

theorem geodesic {θ : ℝ → ℝ} {v : ℝ → Velocity} (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hb : ∀ᶠ i in l, 1/2 < b.r (j i)) :
    ∀ᶠ i in l, Moments (Instant.matrix b.o θ v (t i)) := by
  apply ultra
  intro u hu
  have g := visit ((forward r.late).mono_left hu) (r.wide.filter_mono hu)
  by_cases hm : moving b.o 0 (θ 0) (v 0)
  · have hw := represent r.controlled.tail hv hm
    have h := window (v := fun i => replica b.o 0 θ v (t i)) g (r.event.filter_mono hu)
      (hb.filter_mono hu) (fun _ h => .inl (hw.boost h h.initial))
      (fun i => lapse b.o (t i) (θ (t i)))
    filter_upwards [h,r.arc.filter_mono hu] with i hi ha
    rw [← image_eq hv 0 (hv.zero.ge.trans (active ha))]
    exact hi
  have hw := Rest.exceptional r.controlled.tail hv hm
  exact window (v := fun i => v (t i)) g (r.event.filter_mono hu)
    (hb.filter_mono hu) (fun _ h => .inr (hw.slow h ⟨r.positive,r.buffer.filter_mono hu⟩ h.initial))
    (fun i => lapse b.o (t i) (θ (t i)))

def Protects (W : Mat) :=
  ∀ t, 0 ≤ t → t ≤ 1/100 → ∀ N, Accept W N t →
    invariant N ≠ 0 ∧ ‖special N - special W‖ ≤ t*‖special W‖

theorem protects {W : Mat} (h : Balanced W) (hs : 1 ≤ ‖special W‖) :
    Protects W := fun _ ht hu _ => digit h hs ht hu

end
end Tidal.Guard
