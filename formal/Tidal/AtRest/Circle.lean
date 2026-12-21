import Tidal.AtRest.Terminal
import Tidal.Impulses.Cylinder

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
open Pilot (jump)
open Periods (Cylinder cylinder circle)

def meridians (s : Model) (r : Reference) (y : AddCircle s.P) : Cylinder s.P :=
  Periods.plane s.P (curve s r (Function.invFun (fun x : ℝ => (x : AddCircle s.P)) y))

variable (h : Radial s r)
include h

theorem period (x : ℝ) (k : ℤ) :
    curve s r (x+k • s.P) = curve s r x + jump s.P k := by
  apply (plane s r).injective
  have he (x : ℝ) : r.angle (x+k • s.P) = r.angle x+k*(2*π) := by
    rw [Reference.angle,Reference.angle,zsmul_eq_mul,← h.period]
    ring
  have hh (q : Plane) : plane s r (q+jump s.P k) =
      plane s r q + Uniqueness.step k := by
    change inject s r 0 _ = inject s r 0 q+_
    simp only [zsmul_eq_mul] at he
    ext i
    fin_cases i <;> simp [inject,shift,he,Uniqueness.step]
  rw [hh,curve,curve,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,
    he,Still.launch_shift h.zero (charges r).1 (charges r).2]

theorem above (x : ℝ) :
    meridians s r (x : AddCircle s.P) = Periods.plane s.P (curve s r x) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc := circle s.P
  obtain ⟨k,hk⟩ := (hc.fibers x _).mp (Function.invFun_eq (hc.onto (x : AddCircle s.P))).symm
  unfold meridians
  rw [hk,period h]
  exact (cylinder s.P).shifted _ (k,0)

theorem closed : IsClosedEmbedding (meridians s r) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have hc := circle s.P
  have hd := cylinder s.P
  have hh : Continuous (meridians s r) := by
    apply (hc.openMap.isQuotientMap hc.continuous hc.onto).continuous_iff.mpr
    rw [show meridians s r ∘ (fun x : ℝ => (x : AddCircle s.P)) =
      Periods.plane s.P ∘ curve s r from funext (above h)]
    exact hd.continuous.comp (embedding h).continuous
  apply hh.isClosedEmbedding
  intro x y he
  obtain ⟨u,rfl⟩ := hc.onto x
  obtain ⟨v,rfl⟩ := hc.onto y
  rw [above h,above h] at he
  obtain ⟨k,hk⟩ := (hd.fibers ..).mp he
  exact (hc.fibers u v).mpr ⟨k.1,(embedding h).injective (hk.trans (period h _ _).symm)⟩

theorem cylinder_range :
    Set.range (meridians s r) = {z | Impulses.impulse s 0 z = 0} := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (circle s.P).onto y
    rw [above h,mem_ofPred,Impulses.commute h]
    exact (specification h x).1
  intro hz
  obtain ⟨q,rfl⟩ := (cylinder s.P).onto z
  rw [mem_ofPred,Impulses.commute h] at hz
  exact ⟨_,(above h (endPlane s 0 q 0)).trans (congrArg (Periods.plane s.P) (actual h hz))⟩

end
end Tidal.AtRest
