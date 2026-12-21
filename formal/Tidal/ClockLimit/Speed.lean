import Tidal.ClockLimit.Redshift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall Tidal.Frame
variable {Z : Set Fields} {L : ℝ}

def gamma (s : Model) (b : Launch) (t : ℝ) := (tangentAt s b.1 b.2 t).G

theorem gamma_pos (s : Model) (b : Launch) (ht : s.A ≤ t) : 0 < gamma s b t :=
  (free s b.1 b.2 t ht).1.1

theorem variation (hz : Inside s B Z) (hh : Controls s.K Z L) (b : Launch)
    (ht : t ∈ Icc s.A B) :
    gamma s b s.A ≤ exp (L*(B-s.A))*gamma s b t := by
  have h := Turn.deriv_compare (f := fun u => -L*u) (g := fun u => log (gamma s b u)) ht.1
    (fun u hu => by
      have hf := free s b.1 b.2 u hu.1
      refine ⟨_,_,(hasDerivAt_id' u).const_mul _,(hf.2.2 Axis.O).log hf.1.1.ne',?_⟩
      rw [mul_one]
      exact hh.change _ (hz u ⟨hu.1,hu.2.trans ht.2⟩ (track s b.1 b.2 u)) _ hf.1)
  rw [← log_le_log_iff (gamma_pos s b le_rfl)
    (mul_pos (exp_pos _) (gamma_pos s b ht.1)),log_mul (exp_pos _).ne' (gamma_pos s b ht.1).ne',
    log_exp]
  linarith only [h,mul_le_mul_of_nonneg_left ht.2 hh.pos.le]

def cap (A B L ε : ℝ) := L * exp (L*(B-A)) * (B-A+1) / ε

theorem short (hz : Inside s B Z) (hh : Controls s.K Z L) (hB : s.A ≤ B)
    (hε : 0 < ε) (hb : cap s.A B L ε < gamma s b s.A) :
    elapsed s true b B < ε := by
  have hp : 0 < B-s.A+1 := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hB) one_pos
  have hv := Turn.deriv_compare (f := elapsed s true b) (g := fun u => u*(ε/(B-s.A+1))) hB
    (fun u hu => by
      refine ⟨_,_,derivative s true b hu.1,(hasDerivAt_id' u).mul_const _,?_⟩
      rw [one_mul,clockRate,(flight ..).1]
      change s.N (u,track s b.1 b.2 u)/gamma s b u ≤ _
      have hn : s.N (u,track s b.1 b.2 u) ≤ L := hh.slow _ (hz u hu (track s b.1 b.2 u))
      apply (div_le_div_of_nonneg_right hn (gamma_pos s b hu.1).le).trans
      have hm := hb.trans_le (variation hz hh b hu)
      rw [cap,div_lt_iff₀ hε] at hm
      rw [div_le_div_iff₀ (gamma_pos s b hu.1) hp]
      apply le_of_mul_le_mul_left _ (exp_pos (L*(B-s.A)))
      linarith only [hm])
  rw [zero,sub_zero,← sub_mul] at hv
  refine hv.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  linarith only [hε]

end
end Tidal.ClockLimit
