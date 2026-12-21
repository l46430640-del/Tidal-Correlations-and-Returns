import Tidal.MotionPeak.Polynomial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

open Tides
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ B : ℝ}
    {t θ v d : ι → ℝ} {r : ι → Polar} {x : Core s.K} {n H D P L h z b u w : s.K}

open Sharp Summits
variable {k f g l l₀ m m₀ q q₀ : ι → ℝ} {X Y Z : s.K}

def scalar (o : Orbit) (t θ : ℝ) := Passage.quotient (Rigidity.scalar o (t,θ))

theorem comparison (e : Epoch s a j C) (p : Anchor s a j x)
    (hp : ∀ᶠ i in s.u, Summit (a i) (j i) C (t i) (θ i) (v i)) :
    let A := fun i => scalar (a i).o (t i) (θ i)
    let T := fun i => Passage.scalar (Passage.Q (a i) (j i))
    (∀ᶠ i in s.u, 0 < A i) ∧ Fast s (Sharp.rate s a j t/2) (fun i => A i-T i) := by
  obtain ⟨U,V⟩ := stationary_angle e p hp
  obtain ⟨E,A,W⟩ := powers e p (hp.mono fun _ hi => hi.toWindow)
  have B := (Near.fixed _ (Read.ofNat s 6).neg).mul W
  have D := (Near.fixed _ (Read.ofNat s 3)).mul E.sq
  have hu := p.sweep.nz
  have hv := p.pos
  have N := polynomial (soften A) (soften B) (soften D) U V (by positivity)
  have he (i : ι) : (even (origin (a i) (j i)).H (origin (a i) (j i)).P -
      3*((origin (a i) (j i)).P^2)^2)/|-6*odd (origin (a i) (j i)).H (origin (a i) (j i)).P| =
      Passage.scalar (Passage.Q (a i) (j i)) := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<6),odd_mix,Passage.scalar_eq]
  have hq := zero_lt_one.trans p.sweep.ordered
  have hr := (Read.one s).div p.read_q hq.ne'
  have hM := ((p.read_q.sub hr).pow 2).div
    ((Read.ofNat s 3).mul (p.read_q.add hr)) (by positivity)
  have hx := N.model.eq hM (.of_forall he)
  have hy := N.actual
  rw [hx] at hy
  have hh := hy.positive (div_pos (sq_pos_of_ne_zero
    (sub_pos.mpr (((div_lt_one hq).mpr p.sweep.ordered).trans p.sweep.ordered)).ne') (by positivity))
  constructor
  · filter_upwards [hp,hh] with i hi ha
    rw [scalar,cancel _ (active hi.arc)]
    exact ha
  apply N.error.congr
  filter_upwards [hp] with i hi
  rw [scalar,cancel _ (active hi.arc),← he]
  rfl

end
end Tidal.MotionPeak
