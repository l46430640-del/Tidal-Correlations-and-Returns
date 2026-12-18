import Tidal.Weaver.Input

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! Verify the spatial constraint and the strict energy condition of
the areal existence theorem in its original angular coordinate. -/

open MeasureTheory
variable {A φ : ℝ} {n Q P V : ℝ → ℝ}

def L := 2*π
def chart (t : ℝ) := -L*t

theorem pos : 0 < L := mul_pos two_pos pi_pos

def prepare (r φ : ℝ) (n Q P V : ℝ → ℝ) : Data where
  U _ := 0
  A t := Q (chart t)
  α t := (1/(L*n (chart t)))^2
  β t := log (r*√φ/n (chart t))
  G _ := 0
  H _ := 0
  Ur t := -P (chart t)/(2*r*n (chart t))
  Ar t := -V (chart t)/n (chart t)

theorem shift {f : ℝ → ℝ} (hc : circle f) (t : ℝ) : f (chart (t+1)) = f (chart t) := by
  rw [show chart (t+1) = chart t-L by unfold chart; ring]
  exact hc.2.sub_eq _

theorem dshift {f : ℝ → ℝ} (hc : circle f) (t : ℝ) :
    HasDerivAt (fun s => f (chart s)) (deriv f (chart t)*(-L)) t := by
  have hd : HasDerivAt chart (-L) t := by unfold chart; simpa only [mul_one] using! (hasDerivAt_id' t).const_mul (-L)
  exact ((hc.1.differentiable (by simp) _).hasDerivAt).comp t hd

theorem shift_smooth {f : ℝ → ℝ} (hc : circle f) :
    ContDiff ℝ ∞ (fun t => f (chart t)) :=
  hc.1.comp (show ContDiff ℝ ∞ chart by unfold chart; fun_prop)

theorem wave_energy (hc : Compatible A φ n Q P V)
    (hα : Continuous (prepare (exp (-A)) φ n Q P V).α)
    (hu : Continuous (prepare (exp (-A)) φ n Q P V).Ur)
    (hv : Continuous (prepare (exp (-A)) φ n Q P V).Ar) :
    ∃ a : ℝ, 0 < ∫ t in Icc a (a+1), (prepare (exp (-A)) φ n Q P V).energy (exp (-A)) t := by
  let r := exp (-A)
  let d := prepare r φ n Q P V
  have hr : 0 < r := exp_pos _
  have hL := pos
  have hn := hc.positive
  have ha (t) : 0 < d.α t := by
    simp only [d,prepare]
    exact sq_pos_of_pos (by have := hn (chart t); positivity)
  have hd (t) : deriv d.A t = deriv Q (chart t)*(-L) := (dshift hc.shear t).deriv
  have he : Continuous (d.energy r) := by
    change Continuous d.α at hα
    change Continuous d.Ur at hu
    change Continuous d.Ar at hv
    have hQ : Continuous (deriv d.A) := (shift_smooth hc.shear).continuous_deriv (by simp)
    have hU : d.U = (fun _ => 0) := rfl
    unfold Data.energy
    simp only [h,hU,deriv_const']
    have hm : Continuous (fun t => √(d.α t)) := hα.sqrt
    have h₁ := hu.pow 2 |>.div hm fun x => (sqrt_pos.mpr (ha x)).ne'
    have h₂ := hv.pow 2 |>.div hm fun x => (sqrt_pos.mpr (ha x)).ne'
    exact (h₁.add (hm.mul continuous_const)).add (continuous_const.mul
      (h₂.add (hm.mul (hQ.pow 2))))
  have hh (t : ℝ) : 0 ≤ d.energy r t := by
    unfold Data.energy h
    positivity
  obtain ⟨x,hx⟩ := hc.nonflat
  let t := -x/L
  have ht : deriv d.A t ≠ 0 := by
    rw [hd,show chart t = x by unfold chart t; field_simp]
    exact mul_ne_zero hx (neg_ne_zero.mpr hL.ne')
  have hp : 0 < d.energy r t := by
    have := ha t
    unfold Data.energy h
    positivity
  refine ⟨t-1/2, (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ hh) (he.integrableOn_Icc)).mpr ?_⟩
  have ho : IsOpen (Function.support (d.energy r)) := he.isOpen_support
  apply lt_of_lt_of_le _ (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))
  exact (ho.inter isOpen_Ioo).measure_pos volume ⟨t,hp.ne',by constructor <;> linarith⟩

theorem admissible (hc : Compatible A φ n Q P V) :
    Admissible (exp (-A)) (prepare (exp (-A)) φ n Q P V) := by
  have hL := pos
  have hφ := sqrt_pos.mpr hc.twist
  have hs := shift_smooth hc.density
  have hn (x) := hc.positive (chart x)
  have hQ := shift_smooth hc.shear
  have hP := shift_smooth hc.first
  have hV := shift_smooth hc.second
  let d := prepare (exp (-A)) φ n Q P V
  have ha : ContDiff ℝ ∞ d.α :=
    (contDiff_const.div (contDiff_const.mul hs) fun x => (mul_pos hL (hn x)).ne').pow _
  have hu : ContDiff ℝ ∞ d.Ur :=
    hP.neg.div (contDiff_const.mul hs) fun x => (mul_pos (mul_pos two_pos (exp_pos _)) (hn x)).ne'
  have hv : ContDiff ℝ ∞ d.Ar := hV.neg.div hs fun x => (hn x).ne'
  have hb : ContDiff ℝ ∞ d.β :=
    (contDiff_const.div hs fun x => (hn x).ne').log fun x =>
      (div_pos (mul_pos (exp_pos _) hφ) (hn x)).ne'
  refine ⟨exp_pos _,?_,⟨contDiff_const,fun _ => rfl⟩,⟨hQ,shift hc.shear⟩,
    ⟨ha,?_⟩,⟨hb,?_⟩,⟨contDiff_const,fun _ => rfl⟩,⟨contDiff_const,fun _ => rfl⟩,
    ⟨hu,?_⟩,⟨hv,?_⟩,?_,wave_energy hc ha.continuous hu.continuous hv.continuous⟩
  · intro t
    have := hn t
    simp only [prepare]
    positivity
  · intro x; simp only [prepare,shift hc.density]
  · intro x; simp only [prepare,shift hc.density]
  · intro x; simp only [prepare,shift hc.first,shift hc.density]
  · intro x; simp only [prepare,shift hc.second,shift hc.density]
  · intro t
    have ht := hn t
    have hb := ((hasDerivAt_const t (exp (-A)*√φ)).div
      (dshift hc.density t) ht.ne').log (by dsimp; positivity)
    simp only [Pi.div_apply] at hb
    simp only [prepare,hb.deriv,(dshift hc.shear t).deriv,deriv_const',
      mul_zero,exp_zero,zero_add]
    field_simp
    linear_combination -2*√φ*L*hc.momentum (chart t)

end
end Tidal.Weaver
