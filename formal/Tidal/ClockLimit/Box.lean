import Tidal.ClockLimit.Full

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall Reduced
abbrev Fields := ℝ × Reduced.Vector
def fields (s : Model) (t x : ℝ) : Fields := (t,full s.g (t,x))

def Inside (f : Model) (B : ℝ) (Z : Set Fields) :=
  ∀ t ∈ Icc f.A B, ∀ x : ℝ, fields f t x ∈ Z

theorem box (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (B : ℝ) : ∃ Z, IsCompact Z ∧ Inside s B Z ∧ ∀ᶠ n in atTop, Inside (change s (hY n)) B Z := by
  let V := (fun p : Point => fields s p.1 p.2) '' Stability.slab s.A B s.P
  have hv : IsCompact V := (Stability.compact _ _ _).image
    (continuous_fst.prodMk (Reduced.sol s.solution).smooth.continuous)
  have hi (t : ℝ) (ht : t ∈ Icc s.A B) (x : ℝ) : fields s t x ∈ V := by
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico s.period x 0
    refine ⟨(t,x-k • s.P),⟨ht,Ico_subset_Icc_self (by simpa using hk)⟩,?_⟩
    have hp : Function.Periodic (fun x => full s.g (t,x)) s.P := (Reduced.sol s.solution).period t
    exact Prod.ext rfl (hp.sub_zsmul_eq k)
  refine ⟨_,hv.cthickening (r := 1),fun t ht x => Metric.self_subset_cthickening V
    (hi t ht x),?_⟩
  have h := ha.strip s.period (Reduced.sol s.solution) (.of_forall fun i => Reduced.sol (hY i))
    (B-s.A) 0 one_pos
  filter_upwards [h] with i hh t ht x
  change t ∈ Icc s.A B at ht
  have hb := (hh _ (show |t-s.A| ≤ B-s.A from abs_le.mpr
    (by constructor <;> linarith only [ht.1,ht.2]))).norm zero_le_one x
  apply Metric.closedBall_subset_cthickening (hi t ht x) 1
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def]
  exact max_le (by simp [fields]) hb

def lapse (K : ℝ) (z : Fields) :=
  exp (-z.1)*exp ((six z.2 1+log 2)/2)/K * exp (-z.1-height z.2/2)

def frame (z : Fields) :=
  let v := six z.2
  Vacuum.form ((v 2+v 3)/2) ((v 4+v 5)/2) ((v 2-v 3)/2)
    ((v 4-v 5)/2) (exp ((v 1+log 2)/2))

theorem features (s : Model) (t x : ℝ) :
    lapse s.K (fields s t x) = s.N (t,x) ∧ frame (fields s t x) = s.rates (t,x) := ⟨rfl,rfl⟩

theorem lapse_continuous (K : ℝ) : Continuous (lapse K) := by unfold lapse six height; fun_prop

end
end Tidal.ClockLimit
