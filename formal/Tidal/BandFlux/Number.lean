import Tidal.BandFlux.Box

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


theorem estimate (A : ℝ) (hn : 0 < N) (hh : 0 < H) (hl : 0 < L)
    (hm : MeasurableSet B) :
    (∫⁻ v, count A atZero (portion N H L B) v) ≤ ENNReal.ofReal (4*N*H^2*L)*weight B := by
  rw [(flux A (measurable_portion hm) (fun _ hu => hu.2)).2,← integrate hn hh hl hm]
  refine (setLIntegral_mono (g := fun u => ENNReal.ofReal (H*u 2))
    ((measurable_const.mul (measurable_pi_apply _)).ennreal_ofReal) ?_).trans
      (lintegral_mono_set (fun _ hu => hu.1.1))
  exact fun u hu => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mem_box.mp hu.1.1).2.2.1 hu.1.2.2.1.le)

def dates (A N : ℝ) (B : Set ℝ) (v : Screen) := {t : ℝ |
  0 < t ∧ let x := flow t (Generic.initial A v)
  x 0 ∈ Ico N (2*N) ∧ x 1 = 0 ∧ reading x ∈ B}

def visits (A : ℝ) (S : Set Screen) (v : Screen) :=
  {u | u ∈ S ∧ returned A atZero u v}

theorem total (A : ℝ) (S : Set Screen) (v : Screen) :
    count A atZero S v = (visits A S v).encard := by
  rw [← ENNReal.tsum_set_one,tsum_subtype (visits A S v) (fun _ => (1:ℝ≥0∞))]
  refine tsum_congr fun u => ?_
  by_cases h : u ∈ S ∧ returned A atZero u v <;> simp [visits,Set.indicator,h]

theorem injects (A N : ℝ) (B : Set ℝ) (v : Screen)
    (hp : ∀ t ∈ dates A N B v, flow t (Generic.initial A v) 2 ≠ 0) :
    InjOn (fun t => coordinates (flow t (Generic.initial A v))) (dates A N B v) := by
  intro t ht t' ht' he
  have hh := congrArg atZero he
  rw [recover ht.2.2.1 (hp t ht),recover ht'.2.2.1 (hp t' ht')] at hh
  exact Areal.unique ht.1.le ht'.1.le (congrFun hh 0)

end
end Tidal.BandFlux
