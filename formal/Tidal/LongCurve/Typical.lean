import Tidal.Ribbon.Result

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}

def param (D v : Datum) (ε : ℝ) := D+ε • v
def time (M ε : ℝ) := -M*log ε

theorem earlier (h : Generic.Recurs (flow s x) C) (hs : 0 ≤ s) : Generic.Recurs x C := by
  intro R
  obtain ⟨t,u,σ,l,ht,hu,hw⟩ := h R
  have h₀ := hw.after
  exact ⟨t+s,u,σ,l,by linarith,hu,by linarith,
    by rw [flow_add _ (by linarith) hs,hw.same],hw.family,hw.member,hw.law⟩

theorem typical : ∀ᵐ u : Screen ∂volume, 0 < u 1 → ∃ C, Generic.Recurs (Areal.crossing u) C := by
  filter_upwards [Flux.slice 1 0 recurrence one_pos] with u hu hp
  have he : fill 1 0 u = Areal.crossing u := by ext i; fin_cases i <;> rfl
  rw [he] at hu
  have ha : Active (Areal.crossing u) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
  obtain ⟨o,h₀,h⟩ := exists_orbit ha
  obtain ⟨s,hs,hr⟩ := hu hp.ne'
  have hh : Active (flow s (Areal.crossing u)) := by
    rw [path h₀ h hs.1.le]
    exact active_chart h₀ hs.1.le
  obtain ⟨C,hC⟩ := hr hh
  exact ⟨C,earlier hC hs.1.le⟩

def chart (M : ℝ) (D : Datum) (v : Datum) (ε : ℝ) : Screen :=
  ![time M ε,param D v ε 0,log (param D v ε 1),param D v ε 2]

def inverse (M : ℝ) (D : Datum) (w : Screen) : Screen :=
  let ε := exp (-w 0/M)
  ![ε,(w 1-D 0)/ε,(exp (w 2)-D 1)/ε,(w 3-D 2)/ε]

theorem undo (hm : M ≠ 0) (he : 0 < ε) (hp : 0 < param D v ε 1) :
    unpair (inverse M D (chart M D v ε)) = (ε,v) := by
  have ha : exp (-time M ε/M) = ε := by
    rw [time,neg_mul,neg_neg,mul_div_cancel_left₀ _ hm,exp_log he]
  apply Prod.ext
  · exact ha
  ext i
  change inverse M D (chart M D v ε) ((0:Fin 4).succAbove i) = v i
  rw [Fin.zero_succAbove]
  fin_cases i <;> simp [inverse,chart,ha,exp_log hp] <;>
    simp [param,mul_div_cancel_left₀ _ he.ne']

theorem parameters (hm : M ≠ 0) (D : Datum) :
    ∀ᵐ v : Datum ∂volume, ∀ᵐ ε : ℝ ∂volume, 0 < ε →
      0 < param D v ε 0 → 0 < param D v ε 1 →
      ∃ C, Generic.Recurs (launch (time M ε) (param D v ε)) C := by
  have hd : Differentiable ℝ (inverse M D) := by
    apply differentiable_pi.mpr
    intro i
    have he (a b : ℝ) : a / exp b = a * exp (-b) := by rw [div_eq_mul_inv,exp_neg]
    fin_cases i <;> simp [inverse,he] <;> fun_prop
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn (ae_iff.mp typical)
  have hu := unpair_preserves.symm.quasiMeasurePreserving.ae (ae_iff.mpr
    (show volume {w | ¬w ∉ inverse M D '' {q : Screen | ¬ (0 < q 1 →
        ∃ C, Generic.Recurs (Areal.crossing q) C)}} = 0 by simpa only [not_not,Set.ofPred_mem_eq] using hn))
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu)] with v hv
  filter_upwards [hv] with ε hz he hp hn'
  by_contra hh
  apply hz
  exact ⟨chart M D v ε,fun h => hh (h hp),
    unpair.eq_symm_apply.mpr (undo hm he hn')⟩

end
end Tidal.LongCurve
