import Tidal.Prism.Fields
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set State} (hK : IsCompact K)
    {f : State → E} (hf : ∀ v ∈ K, ContDiffAt ℝ 1 f v) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {v w : State}, v ∈ K → ‖w-v‖ ≤ ε →
      ‖f w-f v‖ ≤ C*‖w-v‖ := by
  let U := {v | ContDiffAt ℝ 1 f v}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun v hv =>
    (show ContDiffAt ℝ 1 f v from hv).eventually (by simp)
  obtain ⟨ε,hε,he⟩ := hK.exists_cthickening_subset_open ho (fun v hv => hf v hv)
  have hl : LocallyLipschitzOn (cthickening ε K) f := by
    intro v hv
    obtain ⟨L,S,hs,hl⟩ := (show ContDiffAt ℝ 1 f v from he hv).exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hs,hl⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hK.cthickening
  refine ⟨ε,1+C,hε,by simp,fun {v w} hv hw => ?_⟩
  have h := mem_cthickening_of_dist_le w v ε K hv (dist_eq_norm_sub w v ▸ hw)
  exact (hC.norm_sub_le h (self_subset_cthickening _ hv)).trans
    (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

def denom (v : State) := 1-v 2*v 3*v 6/2
def scaled (v : State) : Three := (denom v)⁻¹ • rate v

theorem rate_smooth (i j : Fin 3) : ContDiff ℝ 1 (fun v => rate v i j) := by
  fin_cases i <;> fin_cases j <;> simp [rate,expansion,space,gamma,tr,Polar.rates,normal] <;>
    fun_prop

@[local fun_prop] private theorem cast_smooth : ContDiff ℝ 1 Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem wave_smooth (i j : Fin 3) : ContDiff ℝ 1 (fun v => wave v i j) := by
  have he (v : State) : Tides.phase (normal v) = ↑(v 6)+↑(v 7)*Complex.I :=
    (Complex.re_add_im (Tides.phase (normal v))).symm
  fin_cases i <;> fin_cases j <;>
    simp [wave,symbol,reduced,Sym.entry,he] <;> fun_prop

def tensors (v : State) (i j : Fin 3) := (wave v i j,rate v i j,scaled v i j)

theorem smooth (v : State) (h : ‖v‖ ≤ 1) : ContDiffAt ℝ 1 tensors v := by
  have h₁ (i : Fin 8) : |v i| ≤ 1 := (norm_le_pi_norm v i).trans h
  have hp : denom v ≠ 0 := by
    have he : |v 2*v 3*v 6| ≤ 1 := by
      rw [abs_mul,abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (h₁ 2) (abs_nonneg _) (h₁ 3)) (abs_nonneg _) (h₁ 6)
    unfold denom
    linarith only [(abs_le.mp he).2]
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hr := (rate_smooth i j).contDiffAt (x := v)
  refine (wave_smooth i j).contDiffAt.prodMk (hr.prodMk ?_)
  change ContDiffAt ℝ 1 (fun w => (denom w)⁻¹ * rate w i j) v
  exact ((show ContDiff ℝ 1 denom by unfold denom; fun_prop).contDiffAt.inv hp).mul hr

end
end Tidal.Prism
