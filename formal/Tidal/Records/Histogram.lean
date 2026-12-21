import Tidal.Records.Frequency

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

theorem response {Y Y' : ℝ → Images.Triple} (h : Match r A F J Z)
    (hs : Response A F Y) (hy : ∀ᶠ t in atTop, t ∈ A → Y t = Y' (r.clock t)) :
    Response J Z Y' := by
  constructor
  · intro ε hε
    apply forward r
    filter_upwards [hs.close _ hε,hy,h.hits,h.same] with t hc he hi hf hj
    rw [← hf,← he (hi.mpr hj)]
    exact hc (hi.mpr hj)
  intro u v hu hv B hB G hG
  obtain ⟨N,hN⟩ := eventually_atTop.mp hy
  apply forward r
  filter_upwards [hs.law u v hu hv B hB G hG,(h.sample B).late,eventually_ge_atTop N]
    with a hi ha hn
  apply Reference.transfer (r := r)
  apply hi.congr'
  filter_upwards [eventually_ge_atTop r.o.a] with b hb
  have e := ha.segment hb
  simp only [e.ncard_eq]
  congr 1
  exact finsum_mem_eq_of_bijOn r.clock e fun t ht =>
    congrArg G (hN t (hn.trans ht.2.1) ht.1.1)

end
end Tidal.Records
