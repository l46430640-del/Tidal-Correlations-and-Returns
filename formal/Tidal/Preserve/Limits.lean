import Tidal.Preserve.Slice
import Tidal.Universal.All

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

open FreeFall
variable {Z X : ℕ → World} {U : ℕ → Set ℝ}
  {hX : ∀ n, Solution s.P (X n)}

open Pilot Arrivals
variable {S : Set ℝ} {f : ℝ → ℝ} {δ : ℕ → ℝ} {μ q : Plane} {x : ℝ}

structure Proximity (s : Model) (hY : ∀ n, Solution s.P (Y n)) : Prop where
  data : Marked.Converges atTop s.A s.K s.b Y s.g
  orders : Sobolev s Y
  tests : Strict s hY
  rank : ∀ K, IsCompact K → (∀ p ∈ K, rankTwo s p) →
    ∀ᶠ n in atTop, ∀ p ∈ K, rankTwo (change s (hY n)) p

theorem proximity (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g) :
    Proximity s hY := by
  have hh := Marked.geometry s.period s.positive s.solution s.initial hY ha
  exact ⟨hh,slice hh,strict hY ha,fun _ => rank_stable hY ha⟩

def Destination (s : Model) :=
  ∀ μ q : Plane, ∃ y, Tendsto (track s μ q) atTop (𝓝 y) ∧
    label s μ q = Voyage.representative s.period y

theorem destination (h : Typical s) : Destination s := by
  obtain ⟨o,κ,c,θ,C,hg,hs,_⟩ := h
  intro μ q
  have he : ∀ᶠ t in atTop, Pilot.Flight (Pilot.metric s.g (Reduced.charge s.K μ)) (FreeFall.phase s μ q) t :=
    (eventually_ge_atTop s.A).mono fun _ ht => drive _ _ _ ht
  obtain ⟨y,hy⟩ := Arrivals.destination hg hs s.positive he
  have ht : Tendsto (track s μ q) atTop (𝓝 y) := hy
  exact ⟨y,ht,by rw [label,ht.limUnder_eq]⟩

theorem target {g k : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, |g n-k n| < Arrivals.error δ n) (hk : Tendsto k atTop (𝓝 x)) :
    Tendsto g atTop (𝓝 x) := by
  have hh : Tendsto (fun n => g n-k n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (.of_forall fun _ => abs_nonneg _)
        (h.mono fun _ hn => hn.le.trans (min_le_right ..)) Prescription.tol_zero)
  simpa only [zero_add,sub_add_cancel] using! hh.add hk

theorem arrive {b : ℕ → Model} {k : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Stops (b n) μ q ∧ |FreeFall.speed (b n) μ q-k n| < Arrivals.error δ n)
    (hk : Tendsto k atTop (𝓝 x)) : Reaches b μ q x := by
  have hs := target (h.mono fun _ hn => hn.2) hk
  refine ⟨ge_of_tendsto hs (h.mono fun _ hn => hn.1.ordered.le),h.mono fun _ hn => hn.1,hs,?_⟩
  exact ((Complex.continuous_ofReal.comp Images.kasner).continuousAt.tendsto.comp hs).congr'
    (h.mono fun _ hn => hn.1.index.limUnder_eq.symm)

end
end Tidal.Preserve
