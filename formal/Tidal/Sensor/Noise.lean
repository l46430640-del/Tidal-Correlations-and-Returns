import Tidal.Dial.Moments
import Tidal.Plateau.Spread

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open Tidal.Frame Optics Sharp
variable {ι : Type} {s : Scale ι} {M N : ι → Mat} {X : Three (Z s.K)} {μ : ι → ℝ}

theorem moments (h : MRead s M X) (hN : MRead s N X)
    (he : MRead s (fun i => (exp (μ i) : ℂ) • (N i-M i)) 0) (k : ℕ) :
    CFast s μ (fun i => Matrix.trace (N i^k)-Matrix.trace (M i^k)) := by
  suffices ht : MRead s (fun i => M i^k) (X^k) ∧
      MRead s (fun i => (exp (μ i) : ℂ) • (N i^k-M i^k)) 0 by
    simpa only [CFast,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_zero,smul_eq_mul] using
      Precision.trace_read ht.2
  induction k with
  | zero =>
    simp only [pow_zero,sub_self,smul_zero]
    exact ⟨MRead.one s,fun _ _ => CRead.zero s⟩
  | succ k ih =>
    have ha := ih.2.mul hN
    have hb := ih.1.mul he
    rw [zero_mul] at ha
    rw [mul_zero] at hb
    simp only [pow_succ]
    refine ⟨ih.1.mul h,?_⟩
    have hm : MRead s (fun i => (exp (μ i) : ℂ) • (N i^k-M i^k)*N i +
        M i^k*((exp (μ i) : ℂ) • (N i-M i))) 0 :=
      fun p q => by simpa using (ha p q).add (hb p q)
    refine hm.congr (.of_forall fun i => ?_)
    dsimp only
    rw [Matrix.smul_mul,Matrix.mul_smul,← smul_add,sub_mul,mul_sub,sub_add_sub_cancel]

end Sensor

namespace Sensor
open Tidal.Frame Optics Sharp
variable {s : Scale ℕ} {r : ℕ → Polar} {N : ℕ → Mat} {μ : ℕ → ℝ}
    {n H D P h z : s.K}

open scoped Matrix.Norms.Frobenius in
theorem noise (m : Sample s r n H D P h z)
    (hs : ∀ᶠ i in s.u, s.height i ≤ μ i)
    (he : Sharp.Fast s μ (fun i => Optics.weight (A (r i)-N i))) :
    CFast s μ (fun i => Dial.I (N i)-quad (data (r i))) ∧
    CFast s μ (fun i => Dial.J (N i)-cubic (data (r i))) := by
  have ha := mtx m
  have hm := ha.sub (Precision.vanish (Tilt.residue he hs))
  simp only [sub_zero,sub_sub_cancel] at hm
  have hw : MRead s (fun i => (exp (μ i) : ℂ) • (N i-A (r i))) 0 := by
    apply Precision.vanish
    refine (show Read s (fun i => exp (μ i)*Optics.weight (A (r i)-N i)) 0 from he).congr ?_
    filter_upwards with i
    rw [weight_scale _ (exp_pos _).le,Precision.frobenius,Precision.frobenius,norm_sub_rev]
  have hh := moments ha hm hw
  constructor
  · refine CFast.cancel ?_ (CRead.ofNat s 2) two_ne_zero
    apply (hh 2).congr
    filter_upwards with i
    rw [Dial.I,A,(invariants _ (Tides.trace _)).1]
    unfold quad
    ring
  refine CFast.cancel ?_ (CRead.ofNat s 3) (by norm_num)
  apply (hh 3).congr
  filter_upwards with i
  rw [Dial.J,A,(invariants _ (Tides.trace _)).2]
  unfold cubic
  ring

end Sensor

end
end Tidal.Letter
