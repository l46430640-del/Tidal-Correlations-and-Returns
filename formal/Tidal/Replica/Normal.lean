import Tidal.Replica.Record
import Tidal.Replica.Region
import Tidal.Passage.Recurrence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

def Normal (s : Model) (r : Reference) (x : ℝ) :=
  ∀ᶠ t in atTop, Copy s r t x
def length (s : Model) (x T : ℝ) := s.U (T,x)
def elapsed (s : Model) (x T : ℝ) := ∫ y in s.A..T, s.N (y,x)
def elapsedAt (s : Model) (r : Reference) (x t : ℝ) :=
  r.units s*elapsed s x (r.clock t)

theorem delapsed (s : Model) (x T : ℝ) : HasDerivAt (elapsed s x) (s.N (T,x)) T := by
  have hc : Continuous (fun y => s.N (y,x)) :=
    s.smooth_N.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s.A T)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

theorem Copy.elapsed (h : Copy s r t x) :
    HasDerivAt (elapsedAt s r x) (Frame.lapse r.o t (r.angle x)) t := by
  convert! (((delapsed s x _).comp t (Reference.clock_diff h.1)).const_mul (r.units s)) using 1
  exact h.lapse.symm.trans (mul_comm ..)

theorem Reference.time_diff (ht : r.clock r.o.a < T) :
    HasDerivAt r.time (r.o.n (r.time T))⁻¹ T :=
  HasDerivAt.of_local_left_inverse r.continuous_time.continuousAt
    (clock_diff (r.time_mem _)) (r.o.npos (r.time_mem _)).ne'
    ((eventually_gt_nhds ht).mono fun _ h => right h.le)

theorem Reference.time_own (ht : r.o.a < t) :
    HasDerivAt r.time (r.o.n t)⁻¹ (r.clock t) := by
  have hv := time_diff (r.order self_mem_Ici ht.le ht)
  rwa [left ht.le] at hv

theorem Reference.transfer {f : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun t => f (r.clock t)) atTop l) : Tendsto f atTop l :=
  (h.comp r.time_late).congr' <| (eventually_ge_atTop (r.clock r.o.a)).mono
    fun _ ht => congrArg f (right ht)

theorem Represents.normal (h : Represents r s.g) (x : ℝ) : Normal s r x :=
  (eventually_ge_atTop r.o.a).mono fun _ ht => h.copy ht (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)

theorem Cylinder.normal (h : Cylinder s r E J) (hx : x ∈ J) : Normal s r x := by
  filter_upwards [eventually_ge_atTop r.o.a,r.late.eventually (eventually_gt_atTop E)]
    with t ht he
  have hh := h (r.site t x) he hx
  change Copy s r (r.time (r.clock t)) x at hh
  rwa [Reference.left ht] at hh

theorem Normal.local_copy (h : Normal s r x) :
    ∀ᶠ t in atTop, ∀ᶠ T in 𝓝 (r.clock t), Copy s r (r.time T) x ∧ r.clock r.o.a < T := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop r.o.a] with t ht ht'
  have hv : b < r.time (r.clock t) := by rwa [Reference.left ht'.le]
  filter_upwards [r.continuous_time.continuousAt.eventually (le_mem_nhds hv),
    eventually_gt_nhds (r.order self_mem_Ici ht'.le ht')] with T hT hT' using ⟨hb _ hT,hT'⟩

end
end Tidal.Replica
