import Tidal.Impulse.Drift
import Tidal.Pilot.Loss

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing
variable {γ : ℝ → Plane} {s : ℝ}
variable {α : Plane → Plane} {S₀ : Set Plane} {K J : Set ℝ}
  {w δ ε q C : ℝ} {n : ℕ}

abbrev observe (d : Pilot.System P) (o : Orbit) (κ s t : ℝ) (α : Plane → Plane) :=
  d.launch (clock o κ s) (clock o κ t) ∘ α

theorem arrive (d : Pilot.System P) (he : d.form = metric g m)
    (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hr : Recover.Strip o κ c θ u k g) (hk : 1 ≤ k)
    (ha : o.a ≤ s) (hs : s ≤ t) (ht : t ≤ u)
    (x : Plane) (hb : |x 1| ≤ B) :
    |d.launch (clock o κ s) (clock o κ t) x 1| ≤ box M B := by
  let γ (v : ℝ) := d.launch (clock o κ s) v x
  have hd (v : ℝ) (hv : v ∈ Icc s t) : Flight (metric g m) γ (clock o κ v) := by
    rw [← he]
    exact d.flight (add_le_add_left (o.T_le ha hv.1) κ) x
  exact compact hl hm hg hr hk ha hs ht hd (by simpa [γ])

theorem area_lost (d : Pilot.System P) (he : d.form = metric g m)
    (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hr : Recover.Strip o κ c θ t k g) (hk : 1 ≤ k) (ha : o.a ≤ s) (hs : s ≤ t)
    (hα : Lift P α) (hB : ∀ x ∈ S₀, |α x 1| ≤ B) (J : Set ℝ) :
    volume (miss P J (observe d o κ s t α) S₀) ≤ volume J * ENNReal.ofReal (2*box M B) := by
  apply ((d.lift (add_le_add_left (o.T_le ha hs) κ)).comp hα).missed d.pos
  exact fun x hx => arrive d he hl hm hg hr hk ha hs le_rfl _ (hB x hx.2.1)

theorem discarded (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hr : Recover.Strip o κ c θ t k g) (hk : 1 ≤ k) (ha : o.a ≤ s) (hs : s ≤ t)
    (hp : 0 < P) (hα : Lift P α) (hB : ∀ x ∈ S₀, |α x 1| ≤ B)
    (hw : Tiling.Replacement o κ (exp κ) c t θ a b P w δ H r C ε n q J p K) :
    volume (miss P (Icc a b \ K) (observe (model hg hp hm.twist) o κ s t α) S₀) ≤
      ENNReal.ofReal ((b-a)*(δ+2*(C*exp (-clock o κ t))/w)) * ENNReal.ofReal (2*box M B) := by
  have hf : volume (Icc a b \ K) ≠ ⊤ :=
    (measure_mono (sdiff_subset (t := K))).trans_lt (measure_Icc_lt_top ..) |>.ne
  rw [← hw.measure,Measure.real,ENNReal.ofReal_toReal hf]
  exact area_lost _ rfl hl hm hg hr hk ha hs hα hB _

end
end Tidal.Impulse
