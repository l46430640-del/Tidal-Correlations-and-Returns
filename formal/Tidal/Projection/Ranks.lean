import Tidal.Projection.Sparse
import Tidal.Projection.Range
import Tidal.Projection.Rapid
import Tidal.Projection.Quiet

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Ranked (x y z a b : Z R) : Prop where
  fits : Guard.Fits x y z
  pair : y = a ∧ z = b ∨ y = b ∧ z = a
  pos : 0 < ns a
  lower : ns a ≤ ns x
  upper : ns x ≤ ns b
  gap : ns a < ns b
  narrow : ns b < 4*ns a

variable {a b : Z s.K}

theorem Ranked.radii (r : Ranked X Y Z' a b) (h : MRead s m (diag X Y Z')) :
    Read s (fun i => Dial.small (m i)) (ns a) ∧
    Read s (fun i => Dial.middle (m i)) (ns X) ∧
    Read s (fun i => Dial.large (m i)) (ns b) := by
  have hz : X = -(a+b) := by
    rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r.fits.zero
    rw [r.fits.zero,add_comm]
  obtain ⟨hi,hj⟩ := Dial.pair h hz r.pair
  obtain ⟨hl,hr,hm⟩ := Dial.limits hi hj hz r.pos r.lower r.upper r.gap
  exact ⟨hl,hm,hr⟩

theorem Ranked.cubic (r : Ranked X Y Z' a b) :
    ns (X^3+Y^3+Z'^3) = 9*(ns a*ns X*ns b) := by
  rw [pow_succ X 2,pow_succ Y 2,pow_succ Z' 2,sq,sq,sq,Guard.cubic_ns r.fits.zero]
  rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem Ranked.sum (r : Ranked X Y Z' a b) :
    ns X+ns Y+ns Z' = ns a+ns X+ns b := by
  rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem Ranked.gap_eq (r : Ranked X Y Z' a b) :
    ns (X^2+Y^2+Z'^2) = 2*((ns b-ns X)^2+(ns X-ns a)^2+(ns b-ns a)^2) := by
  rw [gaps r.fits.zero]
  rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem Ranked.full (r : Ranked X Y Z' a b) : 0 < ns a*ns X*ns b :=
  mul_pos (mul_pos r.pos (r.pos.trans_le r.lower)) (r.pos.trans r.gap)

/-- The actual coefficient and the estimate have one common reading. -/
structure Pair (s : Scale ι) (m : ι → Mat) (L : s.K) : Prop where
  range : Between L
  exactValue : Read s (fun i => magnitude (m i)) L
  inferred : Read s (fun i => estimate (m i)) L

theorem Pair.congr {L : s.K} (h : Pair s m L) (he : m =ᶠ[s.u] n) : Pair s n L :=
  ⟨h.range,h.exactValue.congr (he.mono fun _ hi => congrArg _ hi),
    h.inferred.congr (he.mono fun _ hi => congrArg _ hi)⟩

theorem Pair.scale {L : s.K} (h : Pair s m L) {c : ι → ℂ}
    (hc : ∀ᶠ i in s.u, c i ≠ 0) : Pair s (fun i => c i • m i) L :=
  ⟨h.range,h.exactValue.congr (hc.mono fun _ hi => (magnitude_scale hi _).symm),
    h.inferred.congr (hc.mono fun _ hi => (estimate_scale hi _).symm)⟩

/-- Relative agreement determines the leading amplitude at every
nonzero model spectrum. -/
theorem quotient {fast : Prop} {u v : s.K}
    (hx : Read s (fun i => defect (m i) fast) 0)
    (hk : Read s (fun i => model (m i) fast) u)
    (hf : Read s (fun i => ‖third (m i)‖^2) v) (hv : v ≠ 0) :
    Read s (fun i => magnitude (m i)) (u/v) := by
  have hh := hx.add (Read.one s)
  simp only [defect,sub_add_cancel,zero_add] at hh
  have ht := (hh.mul hk).div hf hv
  rw [one_mul] at ht
  apply ht.congr
  filter_upwards [hh.nonzero one_ne_zero] with i hi
  have hp : model (m i) fast ≠ 0 := by
    intro he
    rw [he,div_zero] at hi
    exact hi rfl
  rw [div_mul_cancel₀ _ hp,magnitude,div_pow]

end
end Tidal.Projection
