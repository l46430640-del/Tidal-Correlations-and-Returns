import Tidal.Still.Launch
import Tidal.Uniqueness.Torus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem translate (h0 : o.a = 0) (a : Mark) (q : Plane) (k : ℤ) (ht : 0 ≤ t) :
    path o a (q+step k) t = path o a q t+step k := by
  have hd := (translated (flies h0 a q) k).eq ht
  rw [path_zero] at hd
  exact hd.symm

theorem target_shift (z : ℝ) (k : ℤ) :
    target (z+k*(2*π)) = target z+step k := by
  ext i
  fin_cases i <;> simp [target,step]

theorem reverse_shift (h0 : o.a = 0) (a : Mark) (z : ℝ) (k : ℤ) (ht : 0 ≤ t) :
    reverse o a t (z+k*(2*π)) = reverse o a t z+step k := by
  apply sheet_inj a (State.chart o 0) ht
  change path o a _ t = path o a _ t
  rw [translate h0 _ _ _ ht,solve ht,solve ht,target_shift]

theorem launch_shift (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0) (z : ℝ) (k : ℤ) :
    launch o a (z+k*(2*π)) = launch o a z+step k := by
  apply (launch_iff h0 hm hk).mpr
  unfold Lands
  rw [target_shift]
  apply (Tendsto.add_const (step k) (lands h0 hm hk z)).congr'
  exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht => (translate h0 _ _ _ ht).symm

theorem uniform_reverse (h0 : o.a = 0) (hm : a.m = 0) (hk : a.k = 0) :
    TendstoUniformly (reverse o a) (launch o a) atTop := by
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp (compact_reverse h0 hm hk)
    (Icc 0 (2*π)) isCompact_Icc
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he,eventually_ge_atTop (0:ℝ)]
    with t hh ht z
  obtain ⟨k,hk',_⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos two_pos pi_pos) z 0
  simp only [zero_add,zsmul_eq_mul] at hk'
  have hj := hh _ (Ico_subset_Icc_self hk')
  rw [show z = z-k*(2*π)+k*(2*π) by ring,launch_shift h0 hm hk,
    reverse_shift h0 a _ _ ht,dist_add_right]
  exact hj

end
end Tidal.Still
