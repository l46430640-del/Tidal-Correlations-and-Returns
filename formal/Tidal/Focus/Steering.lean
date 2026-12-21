import Tidal.Focus.First
import Tidal.Focus.Response

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

theorem right {f : ℝ → ℝ} (hd : HasDerivAt f a 0)
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), f z ≤ f 0) : a ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [h,self_mem_nhdsWithin] with l hl hp
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (le_of_lt hp)

@[simp] theorem mix_zero (x y : V) : mix x y 0 = x := by simp [mix]

theorem mix_rate (x y : V) (l : ℝ) : HasDerivAt (mix x y) (y-x) l := by
  simpa only [mix,one_smul] using! ((hasDerivAt_id' l).smul_const (y-x)).const_add x

namespace Strip

def gain (s : Strip) (x u v p : V) :=
  s.N.onPath x * (vertical p - v + p*(lateral p - u))

theorem Max.direction (h : s.Max x u v r f k) (hu : Mod r k u) (hv : Mod f k v)
    (hp : s.Adjoint x u v p) (hq : Bound (s.force x u v p) k) :
    p 0 * (s.B (0,x 0)*p 0) + total (s.gain x u v p) ≤ 0 := by
  let U := mix u (lateral p)
  let W := mix v (vertical p)
  have he : s.Adjoint x (U 0) (W 0) p := by simp [U,W,hp]
  obtain ⟨X,hX⟩ := vary (s := s) (x := x) (U := U)
    (by rw [show U 0 = u from mix_zero ..]; exact h.1.travel) (by unfold U mix; fun_prop) (p 0)
  have hh := hX.first (Y := fun _ => lateral p-u) (Z := fun _ => vertical p-v)
    (.of_forall (mix_rate u (lateral p))) (.of_forall (mix_rate v (vertical p))) he
  obtain ⟨ha,hb⟩ := regular hp.rate hq
  apply right hh
  filter_upwards [hX.travel.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with l ht hl hl'
  have hi : l ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hl,hl'⟩
  rw [hX.initial,mix_zero]
  apply h.2 _ _ _ ⟨?_,ht.1⟩ (contract hi hu ha) (contract hi hv hb)
  intro t
  simp only [U,mix_at]
  exact allowed hi (h.1.disk t) (unit p t)

theorem Max.normal (h : s.Max x u v r f k) (hu : Mod r k u) (hv : Mod f k v)
    (hp : s.Adjoint x u v p) (hq : Bound (s.force x u v p) k) :
    p 0 = 0 ∧ u = lateral p ∧ v = vertical p := by
  have h₀ := h.direction hu hv hp hq
  have hb := s.width (0,x 0)
  have hg : ∀ i, 0 ≤ s.gain x u v p i :=
    fun i => mul_nonneg (s.pos _).le (best (h.1.disk i) p i)
  have he := total_zero hg
    (show total (s.gain x u v p) ≤ 0 from le_trans
      (le_add_of_nonneg_left (by nlinarith only [mul_nonneg hb.le (sq_nonneg (p 0))])) h₀)
  have hh (i) := unique_best (h.1.disk i) p i
    ((mul_eq_zero.mp (he i)).resolve_left (s.pos _).ne')
  refine ⟨?_,ContinuousMap.ext fun i => (hh i).1,ContinuousMap.ext fun i => (hh i).2⟩
  rw [show s.gain x u v p = 0 from ContinuousMap.ext he,total,map_zero (Volterra.integral (E := ℝ)),ContinuousMap.zero_apply,
    add_zero] at h₀
  by_contra hn
  nlinarith only [h₀,mul_pos hb (sq_pos_of_ne_zero hn)]

end Strip

end
end Tidal.Focus
