import Tidal.Science.Instrument

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

/-- On an era-ending sweep the lag from the zero is logarithmic,
and both phase and height lose at most a polynomial factor. -/
theorem height_accuracy {ι : Type} {l : Filter ι} {a : Train} {j : ι → ℕ}
    {p : ℝ → Sky.Plane} {t : ι → ℝ} {C δ : ℝ} (r : Series a p C δ l j t)
    (h : ∀ i, 1/2 < a.r (j i)) :
    ∃ K > 0, ∀ᶠ i in l, let u := sampleAt a p (t i)
      let q := Shadow.q a.r (j i)
      |a.o.T (t i)-a.T (j i)| ≤ K*log (a.T (j i)) ∧
      |recover (S u)-q| + |discrepancy u q| ≤ exp (K*log (a.T (j i))-2*a.T (j i)) := by
  obtain ⟨K,hK,A,hA⟩ := Sharp.polynomial C r.positive
  refine ⟨11*K,by positivity,?_⟩
  filter_upwards [r.late.eventually (eventually_ge_atTop A),r.wide,r.buffer,r.event]
    with i hi hw hb he
  let w : Scan C δ := ⟨a,j i,r.controlled,t i,p (t i) 0,hw.arc,hb⟩
  obtain ⟨hs,hu⟩ := hA w hi he
  have ht : |a.o.T (t i)-a.T (j i)| ≤ 5*(K*log (a.T (j i))) :=
    (hw.retained (h i)).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hp : 0 ≤ K*log (a.T (j i)) := (abs_nonneg _).trans hs
  refine ⟨by linarith only [hp,ht],?_⟩
  have hn : 0 ≤ Sharp.error (origin w.a w.j) w.pose (Shadow.q w.a.r w.j) (recover (S w.pose)) := by
    unfold Sharp.error
    positivity
  apply ((le_add_of_nonneg_left hn).trans hu).trans
  apply exp_le_exp.mpr
  have hy : a.T (j i) - 5*(K*log (a.T (j i))) ≤ Sharp.earlier w :=
    le_min (by linarith only [hp]) (by change _ ≤ a.o.T (t i); linarith only [(abs_le.mp ht).1])
  change K*log (a.T (j i)) - _ ≤ _
  linarith only [hy]

end
end Tidal.Letter
