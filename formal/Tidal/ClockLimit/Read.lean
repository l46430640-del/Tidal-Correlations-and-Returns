import Tidal.Preserve.Trace
import Tidal.Focus.Observers
import Tidal.FreeFall.Launch
import Tidal.Tetrad.Frame

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
open Preserve (Data read)

/-- Joint continuity of all the inputs needed by the tidal and geodesic
equations, from convergence of the reduced data on one initial slice. -/
theorem readings (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    {n : ι → ℕ} (hn : Tendsto n l atTop) {u : ι → Point} (hu : Tendsto u l (𝓝 p)) :
    Tendsto (fun i => read (change s (hY (n i))) (u i)) l (𝓝 (read s p)) := by
  refine Tendsto.prodMk_nhds hu (tendsto_pi_nhds.mpr fun j => ?_)
  exact ((Preserve.observe hY ha (H := fun v => v.2 j) (by fun_prop)).near [] p).comp (hn.prodMk hu)

def start (s : Model) (p : Launch) : Launch :=
  (p.1,Prescription.launch s.b p.1 p.2)

theorem continuous_start (s : Model) : Continuous (start s) := by
  have hb (i) := (s.initial.smooth i).continuous
  unfold start Prescription.launch translate Marked.pairing
  apply Continuous.prodMk continuous_fst
  apply continuous_pi; intro i
  fin_cases i <;> simp only [pair] <;> fun_prop

def step (s : Model) (d : Bool) (b : Launch) (t : ℝ) : Plane :=
  if d then FreeFall.phase s b.1 b.2 t else b.2

theorem positions (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (d : Bool) {n : ι → ℕ} (hn : Tendsto n l atTop)
    {a : ι → Launch} (hb : Tendsto a l (𝓝 b))
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 t)) (he : ∀ᶠ i in l, s.A ≤ u i) (ht : s.A ≤ t) :
    Tendsto (fun i => step (change s (hY (n i))) d (a i) (u i)) l (𝓝 (step s d b t)) := by
  cases d
  · exact continuous_snd.continuousAt.tendsto.comp hb
  let y := Reduced.rider s.solution s.period s.positive s.A (start s b)
  have hy : ContinuousAt y t :=
    (drive s b.1 (start s b).2 ht).continuousAt
  have hF := Stability.prolong (Reduced.sol s.solution) (0,1)
  have hl := ha.prolonged (Reduced.sol s.solution) (fun j => Reduced.sol (hY j))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨e,ep,ec⟩ := orbit_local (Reduced.smooth_path s.positive) hF.smooth
    (Reduced.rides s.solution s.period s.positive s.A (t+1) (start s b)) (half_pos hδ)
  have hf := hl.strip s.period hF (.of_forall fun j => Stability.prolong (Reduced.sol (hY j)) (0,1))
    (t+1-s.A) 0 ep
  have ha' := ((continuous_start s).tendsto b).comp hb
  filter_upwards [he,hu.eventually (gt_mem_nhds (lt_add_one t)),hn.eventually hf,
    (Metric.tendsto_nhds.mp ha' _ ep),Metric.tendsto_nhds.mp (hy.tendsto.comp hu) _ (half_pos hδ)]
    with i hi ht' hh hx hy'
  have h₁ : Uniform s.A (t+1) e (lift (Reduced.full (Y (n i)))) (lift (Reduced.full s.g)) :=
    fun v hv z => (hh _ (abs_le.mpr (by constructor <;> linarith only [hv.1,hv.2]))).norm ep.le z
  rw [dist_eq_norm] at hx
  have hv := ec _ hx.le _ h₁ _ (Reduced.rides (hY (n i)) s.period s.positive s.A (t+1)
    (start s (a i))) _ ⟨hi,ht'.le⟩
  rw [← dist_eq_norm] at hv
  exact (dist_triangle _ (y (u i)) _).trans_lt ((add_lt_add hv hy').trans_eq (add_halves δ))

end
end Tidal.ClockLimit
