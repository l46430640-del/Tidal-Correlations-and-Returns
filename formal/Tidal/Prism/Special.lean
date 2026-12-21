import Tidal.Prism.Invariants
import Tidal.Prism.Kasner

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

open scoped Matrix

theorem zero_model (hx : 1 < x) (σ : Side) {c s : ℝ} (hu : c^2+s^2 = 1) :
    let W := back (c:ℂ) s (arc (major x) (1/x:ℝ) ↑(σ.sign : ℝ))
    special W = ↑(Ranks.Kasner (σ.target (parameter x))) := by
  obtain ⟨ha,hb⟩ := invariants hu hx σ
  have hr := gap_pos hx σ
  dsimp only
  rw [special,ha,hb,← index_value hx]
  change 6*(↑(-12*(1/x)*gap σ x^2:ℝ):ℂ)^2 / (↑(4*gap σ x*(1+gap σ x):ℝ):ℂ)^3 = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n := 6),
    ← Complex.ofReal_mul,← Complex.ofReal_div]
  congr 1
  field_simp
  ring

def tsq (v : State) := Matrix.trace (wave v ^ 2)
def tcu (v : State) := Matrix.trace (wave v ^ 3)
def spec (v : State) := (tsq v,special (wave v))

attribute [local fun_prop] wave_smooth

theorem smooth_sq : ContDiff ℝ 1 tsq := by
  unfold tsq
  simp only [sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  fun_prop

theorem smooth_cube : ContDiff ℝ 1 tcu := by
  unfold tcu
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  fun_prop

theorem smooth_spec (v : State) (hv : tsq v ≠ 0) : ContDiffAt ℝ 1 spec v := by
  have ha : ContDiffAt ℝ 1 (fun w => 6*tcu w^2) v :=
    (contDiffAt_const (c := (6:ℂ))).mul (smooth_cube.contDiffAt.pow 2)
  change ContDiffAt ℝ 1 (fun w => (tsq w,6*tcu w^2/tsq w^3)) v
  simp only [div_eq_mul_inv]
  exact smooth_sq.contDiffAt.prodMk (ha.mul ((smooth_sq.contDiffAt.pow 3).inv (pow_ne_zero _ hv)))

theorem stability (hd : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {v w : State},
      ‖v‖ ≤ 1 → 4*δ ≤ (tsq v).re → ‖w-v‖ ≤ ε →
      2*δ ≤ (tsq w).re ∧ ‖special (wave w)-special (wave v)‖ ≤ C*‖w-v‖ := by
  have hc := (isCompact_closedBall (0:State) 1).inter_right
    (isClosed_le (continuous_const (y := 4*δ)) (Complex.continuous_re.comp smooth_sq.continuous))
  obtain ⟨ε,C,hε,hC,h⟩ := transfer hc (f := spec) (fun v hv => smooth_spec v (by
    have hu : 4*δ ≤ (tsq v).re := hv.2
    intro e
    rw [e,Complex.zero_re] at hu
    linarith))
  have hp := zero_lt_one.trans_le hC
  refine ⟨min ε (2*δ/C),C,by positivity,hC,fun {v w} hv ht hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hw
  have he := h ⟨by simpa [mem_closedBall] using hv,ht⟩ h₁
  rw [spec,spec,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at he
  refine ⟨?_,he.2⟩
  have hg := (Complex.abs_re_le_norm _).trans (he.1.trans ((le_div_iff₀' hp).mp h₂))
  rw [Complex.sub_re] at hg
  linarith only [(abs_le.mp hg).1,ht]

end
end Tidal.Prism
