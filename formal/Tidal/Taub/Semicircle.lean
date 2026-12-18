import Tidal.Taub.Kasner

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

namespace Transition

variable {m : Profile} {q k a b : ℝ}

def half (q w : ℝ) : Set ℂ := {z | ‖z‖ = q ∧ 0 < w*z.im}

theorem squared (z : ℂ) : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im]
  ring

theorem strict_re {z : ℂ} {w : ℝ} (hz : z ∈ half q w) : |z.re| < q := by
  have he := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hz.1] at he
  apply lt_of_pow_lt_pow_left₀ 2 (hz.1 ▸ norm_nonneg z)
  rw [sq_abs]
  linarith only [he,sq_pos_of_ne_zero (right_ne_zero_of_mul hz.2.ne')]

theorem identify {z t : ℂ} {w : ℝ} (hz : z ∈ half q w) (ht : t ∈ half q w)
    (hd : ‖1+z‖ = ‖1+t‖) : z = t := by
  have hr : z.re = t.re := by
    have he := congrArg (· ^ 2) hd
    rw [squared,squared,hz.1,ht.1] at he
    linarith only [he]
  have hi := (Complex.normSq_eq_norm_sq z).trans
    ((congrArg (· ^ 2) (hz.1.trans ht.1.symm)).trans (Complex.normSq_eq_norm_sq t).symm)
  rw [Complex.normSq_apply,Complex.normSq_apply,hr] at hi
  refine Complex.ext hr ?_
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show z.im^2 = t.im^2 by linarith only [hi]) with h|h
  · exact h
  have hp := hz.2
  rw [h,mul_neg] at hp
  linarith only [hp,ht.2]

variable (e : Transition m q k a b)
include e

theorem oriented (u : ℝ) : μ m a b u ∈ half q (m.P*m.z) :=
  ⟨(e.arc u).1,(e.arc u).2.1⟩

theorem decreasing : StrictAnti fun u => (μ m a b u).re := by
  intro u v h
  have ht := e.falling h
  rw [← (e.arc v).2.2,← (e.arc u).2.2,squared,squared,(e.arc v).1,(e.arc u).1] at ht
  linarith only [ht]

theorem semicircle : BijOn (μ m a b) univ (half q (m.P*m.z)) := by
  refine ⟨fun u _ => e.oriented u,fun u _ v _ h => e.decreasing.injective (congrArg Complex.re h),?_⟩
  intro z hz
  obtain ⟨hl,hr⟩ := abs_lt.mp (strict_re hz)
  have hq := e.ordered
  have hd : ‖1+z‖ ∈ Ioo (q-1) (q+1) := by
    constructor
    · rw [← sq_lt_sq₀ (by linarith : 0 ≤ q-1) (norm_nonneg _),squared,hz.1]
      linarith
    rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith : 0 ≤ q+1),squared,hz.1]
    linarith
  obtain ⟨u,hu,_⟩ := e.covers hd
  exact ⟨u,mem_univ _,identify (e.oriented u) hz hu⟩

theorem coordinate : Tendsto m.y atBot (𝓝 (-k)) ∧ Tendsto m.y atTop (𝓝 k) := by
  have hk := e.radius
  constructor
  · refine tendsto_order.mpr ⟨fun d hd => .of_forall fun u => hd.trans (e.bounds u).1,?_⟩
    intro d hd
    obtain ⟨c,hl,hr⟩ := exists_between (show -k < min d k by exact lt_min hd (by linarith))
    obtain ⟨u,hu,_⟩ := e.onto ⟨hl,lt_of_lt_of_le hr (min_le_right _ _)⟩
    filter_upwards [eventually_le_atBot u] with v hv
    exact ((e.monotone.monotone hv).trans_eq hu).trans_lt (lt_of_lt_of_le hr (min_le_left _ _))
  refine tendsto_order.mpr ⟨?_,fun d hd => .of_forall fun u => (e.bounds u).2.trans hd⟩
  intro d hd
  obtain ⟨c,hl,hr⟩ := exists_between (show max d (-k) < k from max_lt hd (by linarith))
  obtain ⟨u,hu,_⟩ := e.onto ⟨lt_of_le_of_lt (le_max_right _ _) hl,hr⟩
  filter_upwards [eventually_ge_atTop u] with v hv
  exact (lt_of_le_of_lt (le_max_left _ _) hl).trans_le (hu.symm.trans_le (e.monotone.monotone hv))

theorem limit {l : Filter ℝ} {d : ℝ} (hd : d^2 = k^2) (hy : Tendsto m.y l (𝓝 d)) :
    Tendsto m.Z l (𝓝 (d:ℂ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun u => k^2-2*d*m.y u+d^2) l (𝓝 0) := by
    have he : k^2-2*d*d+d^2 = 0 := by linarith only [hd]
    rw [← he]
    exact (tendsto_const_nhds.sub (hy.const_mul _)).add_const _
  apply (show Tendsto (fun u => √(k^2-2*d*m.y u+d^2)) l (𝓝 0) by simpa using hh.sqrt).congr
  intro u
  rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq]
  apply congrArg Real.sqrt
  have he := m.radius u
  rw [e.product_eq] at he
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Profile.Z]
  linarith only [he]

theorem orientation :
    Tendsto (μ m a b) atBot (𝓝 (q:ℂ)) ∧ Tendsto (μ m a b) atTop (𝓝 (-(q:ℂ))) := by
  have hl : -(k:ℂ)-b ≠ 0 := by exact_mod_cast (by linarith [e.radius,e.positive] : -k-b ≠ 0)
  have hr : (k:ℂ)-b ≠ 0 := by exact_mod_cast (sub_pos.mpr e.gaps.1).ne'
  have h₁ := e.limit (neg_sq k) e.coordinate.1
  rw [Complex.ofReal_neg] at h₁
  have h₂ := e.limit rfl e.coordinate.2
  have he : Cuts.mu a b (-k) = (q:ℂ) := by
    rw [Cuts.mu,div_eq_iff hl]
    exact_mod_cast (show -k-a = q*(-k-b) by linear_combination e.second-e.first)
  have hf : Cuts.mu a b k = -(q:ℂ) := by
    rw [Cuts.mu,div_eq_iff hr]
    exact_mod_cast (show k-a = -q*(k-b) by linear_combination -e.second-e.first)
  rw [← hf,← he]
  exact ⟨(h₁.sub_const _).div (h₁.sub_const _) hl,(h₂.sub_const _).div (h₂.sub_const _) hr⟩

end Transition

end
end Tidal.Taub
