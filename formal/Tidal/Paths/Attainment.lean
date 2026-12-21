import Tidal.Paths.Units

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

theorem choice (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    ∃ p ≥ (1:ℝ), ∃ q ≥ (0:ℝ), Tendsto (fun z => z/stretch p q z) atTop (𝓝 ρ) := by
  rcases hρ.eq_or_lt with he|he
  · subst ρ
    refine ⟨1,le_rfl,1,zero_le_one,?_⟩
    have hf := (tendsto_atTop_add_const_right (α := ℝ) _ 1 tendsto_id).inv_tendsto_atTop
    apply hf.congr'
    filter_upwards [eventually_gt_atTop 0] with z hz
    change (z+1)⁻¹ = _
    unfold stretch
    field_simp
    ring
  refine ⟨1/ρ,(one_le_div he).mpr h₁,0,le_rfl,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with z hz
  simp only [stretch,zero_mul,add_zero]
  field_simp

theorem displayed (h : Normal s r y) :
    Tendsto (Replica.left s y) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.clock_end,h.positive⟩

theorem operate (h : Normal s r y) (hp : 1 ≤ p) (hq : 0 ≤ q) :
    ∃ a γ, Timelike γ s a ∧ γ.T = id ∧ γ.x = (fun _ => y) ∧
      γ.remaining s a =ᶠ[atTop] retarded p q ∘ Replica.left s y := by
  have hd := displayed h
  refine realize s (g := fun t => ratio p q (dial (Replica.left s y t))) ?_
    (tendsto_nhdsWithin_iff.mp ((shrinks hp hq).comp hd)).1
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    h.clock_end.eventually (gt_mem_nhds zero_lt_one),
    (dial_top.comp hd).eventually (eventually_ge_atTop 2)] with t ht ht' ht''
  have hx : HasDerivAt (Replica.left s y) (-s.N (t,y)) t :=
    (delapsed s y t).const_sub (stop s y)
  have hm : Continuous (ratio p q) := by unfold ratio stretch; fun_prop
  have hv := gain hp hq ht''
  refine ⟨hm.continuousAt.comp ((diff_dial ht ht').continuousAt.comp hx.continuousAt),
    hv.1,hv.2,?_⟩
  apply ((diff_retarded p q ht ht').comp t hx).congr_deriv
  ring

end
end Tidal.Paths
