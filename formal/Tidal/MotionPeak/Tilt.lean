import Tidal.MotionPeak.Summit
import Tidal.Summits.Precision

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

/-- Halving a rate uses the product of the two errors, one with
its weight and one without. -/
theorem half (h : Fast s k f) (hz : Read s f 0) : Fast s (k/2) f := by
  apply Read.sq_zero
  have hh := h.mul hz
  apply Read.congr hh
  refine .of_forall fun i => ?_
  change exp (k i)*(f i*f i) = (exp (k i/2)*f i)^2
  rw [sq,mul_mul_mul_comm,← exp_add,add_halves]

theorem soften (h : Near s k f g X) : Near s (k/2) f g X :=
  ⟨h.actual,h.model,half h.error (by simpa only [sub_self] using! h.actual.sub h.model)⟩

theorem stationary_angle (e : Epoch s a j C) (p : Anchor s a j x)
    (hp : ∀ᶠ i in s.u, Summit (a i) (j i) C (t i) (θ i) (v i)) :
    let K := Sharp.rate s a j t/2
    Near s K (fun i => (atPoint a t θ i).h) (fun _ => 0) 0 ∧
    Near s K (fun i => |(atPoint a t θ i).ζ|) (fun _ => 1) 1 := by
  have hw := hp.mono fun _ hi => hi.toWindow
  obtain ⟨h,z,_,_,_,M⟩ := central_window e p hw θ
  obtain ⟨_,hv⟩ := of_bound s (hp.mono fun _ hi => hi.speed)
  have he := (central_signal M hv).eq (Read.zero _) (hp.mono fun _ hi => hi.zero)
  have h0 := (mul_eq_zero.mp he).resolve_left p.sweep.nz
  subst h
  have hh := (walls (u := t) hw (.of_forall fun _ => right_mem_uIcc)).1
  have F : Fast s (Sharp.rate s a j t/2) (fun i => (atPoint a t θ i).h) := by
    apply Fast.cancel _ M.rP p.sweep.nz
    apply ((hh.mul M.rz).mul hv).neg.congr
    filter_upwards [hp] with i hi
    exact (neg_eq_of_add_eq_zero_left hi.zero).trans (mul_comm ..)
  have hz : |z| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
    simpa using M.unit_sq
  have hu := M.rz.abs
  rw [hz] at hu
  refine ⟨Near.vanish M.rh F,hu,Read.one s,?_⟩
  apply Fast.cancel _ (hu.add (Read.one s)) (by norm_num)
  apply (F.mul M.rh).neg.congr
  filter_upwards [M.valid] with i hi
  rw [mul_comm (_-1), ← sq_sub_sq, sq_abs, one_pow]
  linear_combination -hi.2.2

end
end Tidal.MotionPeak
