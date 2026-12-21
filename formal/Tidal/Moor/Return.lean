import Tidal.Moor.Existence
import Tidal.Moor.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}
open Landing Tiling
variable {t₁ H L : ℝ}

def Close (o : Turn.Orbit) (κ θ t : ℝ) (k : ℕ) (v : Sheet) :=
  ∀ t₁ ∈ Icc o.a t, ∀ x, Delta 1 k x (exp (-4*clock o κ t))
    (row v (clock o κ t₁)) (Meridian.arc o κ θ t₁)

theorem back (hp : exp κ*P = 2*π) (hP : 0 < P) (hr : Evolve.Reference o
    (Meridian.sheet o κ θ) k L κ t) (hL : 1 ≤ L)
    (hz : Exposure.Strip o κ H t) (hk : Barrier.high k m (Amplify.total k L))
    (ha : 1 ≤ clock o κ t) (hb : 0 ≤ B) (he : 2*B ≤ exp (clock o κ t))
    (hh : exp (-clock o κ t) ≤ h) (hu : h ≤ exp (-clock o κ t/2))
    (hc : ∀ x, Cost (clock o κ t) h B (m-1) p (base o (exp κ) c t θ) x)
    (hv : Run P (clock o κ t) (data (clock o κ t) p) v) :
    Close o κ θ t k v := by
  have hw : |Barrier.scale (clock o κ t)| ≤ h := by
    rw [Barrier.scale,abs_of_pos (exp_pos _)]
    exact (Barrier.scale_le (zero_le_one.trans ha)).trans hh
  have hi (y) : Delta (Barrier.scale (clock o κ t)) k y (2*B*h^m)
      (row (follow v o κ) (Barrier.start o t))
      (row (Meridian.sheet o κ θ) (Barrier.start o t)) := by
    change Delta _ _ _ _ (row v (clock o κ (Barrier.time o (Barrier.start o t))))
      (Meridian.arc o κ θ (Barrier.time o (Barrier.start o t)))
    rw [Barrier.initial hz.active,hv.start,← radial hz.active κ c θ]
    have hg := diff (hc y) ((exp_pos _).trans_le hh) hw
    have hm := hk.1
    rw [show m-1+1 = m by omega] at hg
    exact fun i => (hg i).lower (by omega)
  intro t₁ h₁ x
  have hj := Evolve.compare (hv.follow_clock o κ) (Meridian.driven hp o θ) hr hL hz hP
    hk ha hb he ((exp_pos _).le.trans hh) hu hi (Barrier.reach h₁) x
  change Delta _ _ _ _ (row v (clock o κ (Barrier.time o (Barrier.start o t₁))))
    (Meridian.arc o κ θ (Barrier.time o (Barrier.start o t₁))) at hj
  rwa [Barrier.initial h₁.1] at hj

theorem single (hp : exp κ*P = 2*π) (hP : 0 < P)
    (hr : Evolve.Reference o (Meridian.sheet o κ θ) k L κ t) (hL : 1 ≤ L)
    (hz : Exposure.Strip o κ H t) (hk : Barrier.high k m (Amplify.total k L))
    (ha : 1 ≤ clock o κ t) (hb : 0 ≤ B) (he : 2*B ≤ exp (clock o κ t))
    (hh : exp (-clock o κ t) ≤ h) (hu : h ≤ exp (-clock o κ t/2))
    (hf : b-a ≤ P) (hrp : Replacement o κ (exp κ) c t θ a b P h δ B r C ε m q J p K) :
    ∃ v, Run P (clock o κ t) (data (clock o κ t) p) v ∧ Close o κ θ t k v := by
  obtain ⟨v,hv⟩ := (replacement hP hf hz.active hrp).exists_run (clock o κ t)
  exact ⟨v,hv,back hp hP hr hL hz hk ha hb he hh hu hrp.small hv⟩

end
end Tidal.Moor
