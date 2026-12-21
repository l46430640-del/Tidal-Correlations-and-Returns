import Tidal.ClockLimit.Intervals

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

theorem match_time (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (d : Bool) {n : ι → ℕ} (hn : Tendsto n l atTop)
    {a : ι → Launch} (hb : Tendsto a l (𝓝 b))
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 t)) (he : ∀ᶠ i in l, s.A ≤ u i) (ht : s.A ≤ t) :
    ∃ w : ι → ℝ, Tendsto w l (𝓝 t) ∧
      ∀ᶠ i in l, s.A ≤ w i ∧ elapsed (change s (hY (n i))) d (a i) (w i) = elapsed s d (a i) (u i) := by
  let g := fun i => elapsed (change s (hY (n i))) d (a i)
  let v := fun i => elapsed s d (a i) (u i)
  have hv : Tendsto v l (𝓝 (elapsed s d b t)) :=
    regular (s := s) (Y := fun _ => s.g) (fun _ => s.solution)
      (Prescription.reflexive s.g s.A) d hn hb hu he ht
  have hm (y : ℝ) (hy : s.A ≤ y) : Tendsto (fun i => g i y) l (𝓝 (elapsed s d b y)) :=
    regular hY ha d hn hb tendsto_const_nhds (.of_forall fun _ => hy) hy
  have upper (y : ℝ) (hy : t < y) : ∀ᶠ i in l, v i < g i y :=
    hv.eventually_lt (hm y (ht.trans hy.le)) (increasing s d b ht (ht.trans hy.le) hy)
  have hi (i : ι) : StrictMonoOn (g i) (Ici s.A) := increasing _ _ _
  have hw : ∀ᶠ i in l, ∃ y, s.A ≤ y ∧ g i y = v i := by
    filter_upwards [upper _ (lt_add_one t),he] with i hu' he'
    have hc : ContinuousOn (g i) (Icc s.A (t+1)) :=
      fun _ hx => (derivative (change s (hY (n i))) d (a i) hx.1).continuousAt.continuousWithinAt
    have h₀ : g i s.A ≤ v i := by
      have hi := (increasing s d (a i)).monotoneOn (mem_Ici.mpr le_rfl) he' he'
      rw [show g i s.A = 0 from zero (change s (hY (n i))) d (a i)]
      rwa [zero] at hi
    obtain ⟨y,hy,hv'⟩ := intermediate_value_Icc (ht.trans (lt_add_one t).le) hc
      (show v i ∈ _ from ⟨h₀,hu'.le⟩)
    exact ⟨y,hy.1,hv'⟩
  let R := fun i y => s.A ≤ y ∧ g i y = v i
  choose! w hw' using (show ∀ i, (∃ y, R i y) → ∃ y, R i y from fun _ h => h)
  have hw : ∀ᶠ i in l, s.A ≤ w i ∧ g i (w i) = v i := hw.mono hw'
  refine ⟨w,tendsto_order.mpr ⟨?_,?_⟩,hw⟩
  · intro y hy
    rcases lt_or_ge y s.A with hl|hl
    · exact hw.mono fun _ h => hl.trans_le h.1
    have hlt := (hm y hl).eventually_lt hv (increasing s d b hl ht hy)
    filter_upwards [hw,hlt] with i hi' hf
    exact (hi i).lt_iff_lt hl hi'.1 |>.mp (hf.trans_eq hi'.2.symm)
  intro y hy
  filter_upwards [hw,upper y hy] with i hi' hf
  exact ((hi i).lt_iff_lt hi'.1 (ht.trans hy.le)).mp (hi'.2.trans_lt hf)

end
end Tidal.ClockLimit
