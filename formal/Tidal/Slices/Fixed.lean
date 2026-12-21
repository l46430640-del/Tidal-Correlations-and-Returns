import Tidal.Slices.Cone

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


/-! Project the full crossing section onto an arbitrary area by the
exact symmetry alone. The projection retains the sign of the radial
momentum, and no return-time Jacobian is needed. -/

def project (T : ℝ) (v : Screen) : Screen :=
  ![v 0-T,exp (v 0-T)*v 1,exp (v 2+(v 0-T)),v 3+2*(v 0-T)]

theorem projection (T : ℝ) (v : Screen) :
    Ribbon.launch T (unpair (project T v)).2 = shift (T-v 0) (Areal.crossing v) := by
  have he : (unpair (project T v)).2 = tail (project T v) := by
    ext i
    change project T v ((0:Fin 4).succAbove i) = project T v i.succ
    rw [Fin.zero_succAbove]
  rw [he]
  ext i
  fin_cases i <;> simp [Ribbon.launch,tail,project,shift,Areal.crossing] <;> ring

theorem onto (T : ℝ) (v : Screen) (hp : 0 < v 2) : ∃ w, project T w = v := by
  refine ⟨![v 0+T,exp (-v 0)*v 1,log (v 2)-v 0,v 3-2*v 0],?_⟩
  ext i
  fin_cases i <;> simp [project,exp_log hp,← mul_assoc,← exp_add]

theorem fixed (T : ℝ) : ∀ᵐ b : Datum ∂volume,
    0 < b 1 → b 0 ≠ 0 → Universal (Ribbon.launch T b) := by
  have hd : Differentiable ℝ (project T) := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [project] <;> fun_prop
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn (ae_iff.mp crossing)
  have ha : ∀ᵐ v : Screen ∂volume, 0 < v 2 → v 1 ≠ 0 →
      Universal (Ribbon.launch T (unpair v).2) := by
    rw [ae_iff]
    apply measure_mono_null _ hn
    intro v hv
    obtain ⟨hp,hv⟩ := Classical.not_imp.mp hv
    obtain ⟨w,rfl⟩ := onto T v hp
    refine ⟨w,fun h => hv fun h₁ => ?_,rfl⟩
    rw [projection]
    exact (h (fun he => h₁ (mul_eq_zero_of_right _ he))).translate _
  obtain ⟨s,hs⟩ := (Measure.ae_ae_of_ae_prod
    (unpair_preserves.symm.quasiMeasurePreserving.ae ha)).exists
  filter_upwards [hs] with b hb hp hq
  rw [MeasurableEquiv.apply_symm_apply] at hb
  exact hb hp hq

theorem radial (T : ℝ) : ∀ᵐ b : Datum ∂volume, 0 < b 1 →
    ∀ s : ℝ, let x := shift s (Ribbon.launch T b)
    (∃ o : Orbit, o.a = 0 ∧ Turn.State.chart o 0 = x) ∧
      ∃ C, 1 ≤ C ∧ ∀ o : Orbit, o.a = 0 → Turn.State.chart o 0 = x → Survey o C := by
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hh : ∀ᵐ b : Datum ∂volume, b 0 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure ℝ)) 0).ae hn
  filter_upwards [fixed T,hh] with b hb hp hv s
  have ha : Active (Ribbon.launch T b) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
  obtain ⟨C,hC,hr⟩ := hb hv hp s
  exact ⟨exists_orbit (active ha s),C,hC,fun _ h0 he => ⟨h0,he.symm ▸ hr⟩⟩

end
end Tidal.Slices
