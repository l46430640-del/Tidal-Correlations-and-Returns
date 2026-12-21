import Tidal.Evolve.Bank

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Evolve
noncomputable section
open scoped NNReal

open Weighted Real AreaWave Weaver Amplify
open scoped ContDiff ENat
variable {f g : Scalar} {u v : Sheet} {ρ : ℝ → ℝ}
  {P w s x t C U Z J K κ E : ℝ} {k j m : ℕ} {o : Turn.Orbit}
open Barrier
variable {B h : ℝ}

def Reference (o : Turn.Orbit) (v : Sheet) (k : ℕ) (C κ t : ℝ) :=
  ∀ s ∈ Icc (start o t) 0, ∀ x,
    Background (Barrier.scale (Landing.clock o κ t)) k x C (Exposure.size o (Barrier.time o s))
      (Exposure.twistSq o (Barrier.time o s)) (Exposure.shear o (Barrier.time o s)) (row v s)

theorem Driven.contact (hu : Driven u (rate o) P) (hv : Driven v (rate o) P)
    (hr : Reference o v k C κ t) (hc : 1 ≤ C) (ha : 0 ≤ Landing.clock o κ t)
    (hs : s ∈ Icc (start o t) 0)
    (he : ‖bank u v (Barrier.scale (Landing.clock o κ t)) k (s,x)‖ ≤ radius (Landing.clock o κ t)) :
    Stability.Bound (bank u v (Barrier.scale (Landing.clock o κ t)) k)
      (price o (total k C) s) s x := by
  have hw := he.trans (radius_le ha)
  have ht := active o s
  exact hu.bound hv (exp_pos _) hw
    ⟨hc,Exposure.nonneg ht,(Exposure.twist_pos ht).le,Exposure.shear_nonneg ht,
      norm_nonneg _,hw.trans (unit ha)⟩ (hr s hs x)

theorem release (E : ℝ) (k : ℕ) :
    small k E ≤ Barrier.scale E^k*exp (-4*E) := by
  rw [small,Barrier.scale,← exp_nat_mul,← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem compare (hu : Driven u (rate o) P) (hv : Driven v (rate o) P)
    (hr : Reference o v k C κ t) (hc : 1 ≤ C)
    (hz : Exposure.Strip o κ K t) (hp : 0 < P)
    (hh : high k m (total k C)) (ha : 1 ≤ Landing.clock o κ t)
    (hb : 0 ≤ B) (he : 2*B ≤ exp (Landing.clock o κ t))
    (hw : 0 ≤ h) (hl : h ≤ exp (-Landing.clock o κ t/2))
    (hi : ∀ y, Delta (Barrier.scale (Landing.clock o κ t)) k y (2*B*h^m)
      (row u (start o t)) (row v (start o t)))
    (hs : s ∈ Icc (start o t) 0) (x : ℝ) :
    Delta 1 k x (exp (-4*Landing.clock o κ t)) (row u s) (row v s) := by
  have ha' := zero_le_one.trans ha
  let w := Barrier.scale (Landing.clock o κ t)
  have hm := improve hz hp (total_pos k hc).le hh ha hb he hw hl
    (hu.continuous hv w k) (hu.periodic hv w k) (fun y => collect (hi y))
    (fun _ h₁ h₂ => hu.contact hv hr hc ha' h₁ h₂) hs x
  exact fun i => (hu.delta hv w k s x i).release (exp_pos _) (unit ha')
    (hm.trans (release _ k))

end
end Tidal.Evolve
