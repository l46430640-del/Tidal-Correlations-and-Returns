import Tidal.Transport.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

theorem difference {u v a b : ℝ} (hp : |u-v| ≤ a)
    (hq : |(x+u)-(y+v)| ≤ b) : |x-y| ≤ b+a := by
  rw [show x-y = (x+u-(y+v))-(u-v) by ring]
  exact (abs_sub ..).trans (add_le_add hq hp)

theorem cost (s : Model) (r : Reference) (g : FinalGauge r.o r.offset)
    (hL : Slope (fun y => final s r g y 0) L) (hD : Slope (s.b 1) D) (μ : Plane) (x y : ℝ) :
    |Marked.pairing μ (final s r g x)-Marked.pairing μ (final s r g y)| ≤
      (|μ 0| *L+|μ 1| *D)*|x-y| := by
  have he : |final s r g x 1-final s r g y 1| ≤ D*|x-y| := by
    simpa only [final,Matrix.cons_val,add_sub_add_right_eq_sub] using hD x y
  rw [Marked.pairing,Marked.pairing,add_sub_add_comm,← mul_sub,← mul_sub,add_mul,
    mul_assoc,mul_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hL x y) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem position_bound (i : Fin 2) : ∃ D, ∀ t ≥ 0, ∀ z,
    |(flow s (r.clock t) z).2 i-(finish s z).2 i| ≤ D*remaining r l t := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨M,hM,hm⟩ := primitive_bound s i
  let c := (![firstBound r.o r.offset,secondBound r.o] : Plane) i
  let d := (![factor s r,scale s r] : Plane) i
  have hd : 0 < d := by fin_cases i; exact factor_pos ..; exact scale_pos ..
  refine ⟨c*exp r.κ/d+M,fun t ht z => ?_⟩
  let v := flow s (r.clock t) z
  let w := finish s z
  have hc : |(Optical.phase r.o r.offset (encode s r z) t).2 i -
      (Optical.land g (encode s r z)).2 i| ≤ c*(l-horizon r.o t) := by
    obtain ⟨he,hf⟩ := (hw.translations r.offset (encode s r z).1).2.2 t ht
    let v := encode s r z
    fin_cases i
    · change |v.2 0+Uniqueness.X _ _ _ _ t-(v.2 0+Optical.shift _ _ _ 0)| ≤ _
      rw [add_sub_add_left_eq_sub]
      exact he
    change |v.2 1+Y _ _ _ t-(v.2 1+Optical.shift _ _ _ 1)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hf
  rw [← h.conjugate ht,← (h.ends hw g z).2] at hc
  have eq (u : Space) :
      (encode s r u).2 i = d*(u.2 i+antiderivative (s.b i) (u.1.2 0)) := by
    fin_cases i <;> rfl
  rw [eq,eq,← mul_sub,abs_mul,abs_of_pos hd] at hc
  rw [add_mul]
  refine difference ((hm (v.1.2 0) (w.1.2 0)).trans
    (mul_le_mul_of_nonneg_left (h.displacement hw ht z) hM)) ?_
  apply le_of_mul_le_mul_left _ hd
  refine hc.trans_eq ?_
  unfold remaining
  field_simp

theorem canonical_bound (g : FinalGauge r.o r.offset)
    (hL : Slope (fun y => final s r g y 0) L) (hD : Slope (s.b 1) D)
    (ht : 0 ≤ t) (z : Space) :
    |(flow s (r.clock t) z).1.2 1-(finish s z).1.2 1| ≤
      gain (z.1.1 0)*(exp (-r.clock t)*r.o.h t)/s.K +
      (|z.1.1 0| *L+|z.1.1 1| *D)*|(flow s (r.clock t) z).1.2 0-(finish s z).1.2 0| := by
  let v := flow s (r.clock t) z
  let w := finish s z
  let μ := z.1.1
  let u := fun y => Marked.pairing μ (final s r g y)
  have hp := h.estimate g (h.after ht) z.1.1 z.1.2
  rw [Reference.left (h.zero.le.trans ht),error,← h.terminal hw g z,rest,(h.coordinates hw z).1] at hp
  rw [mul_comm] at hp
  have hh : |v.1.2 1-u (v.1.2 0)-(w.1.2 1-u (w.1.2 0))| ≤
      gain (μ 0)*(exp (-r.clock t)*r.o.h t)/s.K := by
    apply (le_div_iff₀ s.positive).mpr
    simpa only [μ,w,v,u,flow,evolve,Matrix.cons_val,(h.coordinates hw z).1] using hp
  have hv := cost s r g hL hD μ (v.1.2 0) (w.1.2 0)
  change |v.1.2 1-w.1.2 1| ≤ _
  rw [show v.1.2 1-w.1.2 1 = (v.1.2 1-u (v.1.2 0)-(w.1.2 1-u (w.1.2 0))) +
    (u (v.1.2 0)-u (w.1.2 0)) by ring]
  exact (abs_add_le ..).trans (add_le_add hh hv)

end Radial

end
end Tidal.Transport
