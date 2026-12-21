import Tidal.Preserve.Outcome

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

variable {M : ℕ → ℝ}

variable (h : Fits s hX hY Z U (fun _ => S) (fun _ => f) δ M)
include h

theorem normals : OnNormals s hY Z U S f := by
  filter_upwards [h.standing] with y hy hc
  refine ⟨fun hs => (hy hc).mono fun _ hn => (hn.1 hs).self_of_nhds,?_⟩
  intro hs
  have he := (hy hc).mono fun _ hn => (hn.2 hs).self_of_nhds
  have ht : Tendsto (fun n => Island.parameter (Y n) y) atTop (𝓝 (f y)) :=
    target (he.mono fun _ hn => hn.2) tendsto_const_nhds
  refine ⟨he.mono fun _ hn => hn.1,ht,?_⟩
  exact ((Complex.continuous_ofReal.comp Images.kasner).continuousAt.tendsto.comp ht).congr'
    (he.mono fun n hn => ((h n).measured.speciality.tendsto_at hn.1).limUnder_eq.symm)

theorem flights : OnFlights s hX hY Z S f := by
  intro μ
  filter_upwards [h.fixed μ] with q hq hc x b
  refine ⟨fun hs => ((hq hc).and hs).mono fun _ hn => hn.1.1 hn.2,?_⟩
  intro hs
  have he := ((hq hc).and hs).mono fun _ hn => hn.1.2 hn.2
  exact ⟨he.mono fun _ hn => ⟨hn.1,hn.2.trans_le (min_le_right ..)⟩,fun _ => arrive he⟩

theorem outcome (ha : Prescription.Asymptotic s.A X s.g)
    (hd : ∀ n, Destination (change s (hX n))) : Outcome s hX hY Z U S f := by
  have hh := h.approximation ha
  exact ⟨proximity hX ha,hd,hh,proximity hY hh.convergence,fun n => (h n).measured,
    fun hs => h.full ha (.of_forall fun _ _ => .of_forall fun _ => by simp [hs]),
    normals h,flights h⟩

end
end Tidal.Preserve
