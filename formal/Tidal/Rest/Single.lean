import Tidal.Rest.Prediction

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! A single formula from the measured matrix, with two
decisions: the sign of S, then the boost. No initial momentum
or time derivative enters the prediction. -/

def earlyCut (M : Mat) := decide ((special M).re < 0)
def gain (M : Mat) := (result M (earlyCut M)).G
def time (M : Mat) := forecast M (earlyCut M)
def usable (M : Mat) := finite M (earlyCut M)

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}
variable {b : Train} {C c : ℝ} {j : ι → ℕ} {l : Filter ι}

def Test (s : Scale ι) (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity)
    (t u : ι → ℝ) (fast : Prop) :=
  let W i := matrix o θ v (t i)
  (∀ᶠ i in s.u, usable (W i) ∧ (fast ↔ 2 ≤ gain (W i))) ∧
    Read s (fun i => 1/gain (W i) - if fast then 0 else 1) 0 ∧
    Read s (fun i => time (W i)/Duration.left o θ v (t i)-1) 0 ∧
    Read s (fun i => time (W i)/(proper o θ v (u i)-proper o θ v (t i))-1) 0

theorem automatic {fast : Prop} (hw : Clock b.o θ v) (r : Visit s b j t C)
    (he : ∀ᶠ i in s.u, event (pose b.o (t i) (θ (t i))))
    (h : ∀ low, (∀ᶠ i in s.u, cut low (pose b.o (t i) (θ (t i)))) →
      Predicts s b.o θ v t u low fast) : Test s b.o θ v t u fast := by
  let x i := pose b.o (t i) (θ (t i))
  obtain ⟨low,hh⟩ : ∃ low : Bool, ∀ᶠ i in s.u, cut low (x i) := by
    rcases s.u.em (fun i => passage (x i)) with hp|hp
    · exact ⟨true,hp⟩
    exact ⟨false,(he.and hp).mono fun _ hi => hi.1.resolve_left hi.2⟩
  have hl : ∀ᶠ i in s.u, earlyCut (matrix b.o θ v (t i)) = low := by
    filter_upwards [hh,r.starts] with i hi ht
    have hv := hw.unit _ (hw.zero.ge.trans ht.active)
    rw [earlyCut,Instant.matrix,Boost.index hv (pose_valid ht.active _) (lapse_pos ht.active _)]
    cases low
    · exact decide_eq_false (not_lt.mpr (zero_le_one.trans (show finish (x i) from hi).2.le))
    exact decide_eq_true (show passage (x i) from hi).2
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h low hh
  refine ⟨?_,h₁.congr ?_,h₂.congr ?_,h₃.congr ?_⟩
  · filter_upwards [h₀,hl] with i hi he
    simp only [usable,gain,he]; exact hi
  all_goals
    filter_upwards [hl] with i hi
    simp only [time,gain,hi]

end
end Tidal.Rest
