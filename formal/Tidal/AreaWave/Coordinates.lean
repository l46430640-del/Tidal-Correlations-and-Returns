import Tidal.AreaWave.Angular

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

variable {r : ℝ} {q : Weaver.Data} {v : Point → Fin 6 → ℝ}
  {p : Point} {x : ℝ}

/-! Reparametrize the solution by the original radius R > 0.
All identities involving two derivatives are local on this open set. -/

def place (r : ℝ) (p : Point) : Point := (log r-log p.1,p.2)

def read (r : ℝ) (F : Scalar) (p : Point) := F (place r p)

def world (r : ℝ) (q : Weaver.Data) (v : Sheet) : Weaver.Metric where
  U := read r (length q v)
  A := read r (shift r q v)
  α := read r (lapse r v)
  β := read r (potential r v)
  G := read r (firstForm r q v)
  H := read r (secondForm r q v)

variable {F G : Scalar} {y₀ : ℝ}

theorem placed (hr : 0 < r) (hp : 0 < p.1) : area r (place r p) = p.1 := by
  rw [area,place]
  dsimp only
  rw [neg_sub,exp_sub,exp_log hp,exp_log hr]
  field_simp

theorem smooth_place (r : ℝ) (hp : 0 < p.1) : ContDiffAt ℝ ∞ (place r) p :=
  (contDiffAt_const.sub (contDiffAt_fst.log hp.ne')).prodMk contDiffAt_snd

theorem reading (r : ℝ) (h : ContDiff ℝ ∞ F) (hp : ∀ p : Point, F (p.1,p.2+1) = F p) :
    Regular 1 (read r F) where
  smooth ht := h.contDiffAt.comp _ (smooth_place _ ht)
  period {R} _ x := hp (place r (R,x))

theorem radial_value (hp : 0 < p.1) (h : ContDiffAt ℝ ∞ F (place r p))
    (hy : Along (place r p) T F y₀) :
    rad (read r F) p = -y₀/p.1 := by
  have hv := (value h).unique hy
  have hr : DifferentiableAt ℝ (read r F) p :=
    (h.comp p (smooth_place _ hp)).differentiableAt (by simp)
  have hh := motion (p := place r p) (h.differentiableAt (by simp))
    (((hasDerivAt_id' p.1).log hp.ne').const_sub (log r)) (hasDerivAt_const p.1 p.2) rfl
  apply (radial (R := p.1) (x := p.2) hr).unique
  apply hh.congr_deriv
  rw [show rad F (place r p) = _ from hv]
  ring

theorem angle_value (hp : 0 < p.1) (h : ContDiffAt ℝ ∞ F (place r p))
    (hy : Along (place r p) X F y₀) :
    ang (read r F) p = y₀ := by
  have hr : DifferentiableAt ℝ (read r F) p :=
    (h.comp p (smooth_place _ hp)).differentiableAt (by simp)
  exact (angular (R := p.1) (x := p.2) hr).unique (at_angle (p := place r p) (g := F) h hy)

theorem twice (hp : 0 < p.1) (he : ∀ q : Point, 0 < q.1 → F q = G q)
    (k : Point) : diff k F p = diff k G p := by
  have he' : F =ᶠ[𝓝 p] G :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)).mono fun q hq => he q hq
  unfold diff
  rw [he'.fderiv_eq]

theorem log_along {q : Point} (h : Along p q F y₀) (h₀ : F p ≠ 0) :
    Along p q (fun y => log (F y)) (y₀/F p) := by
  simpa only [line_zero] using! HasDerivAt.log h (by simpa only [line_zero])

namespace Frame
variable (g : Frame r q v) (hp : 0 < p.1)
include g hp

theorem U_R : rad (world r q v).U p = read r (fun j => -w v j/(2*area r j)) p := by
  change rad (read r (length q v)) p = _
  rw [radial_value hp g.sm_length.contDiffAt (g.Tlength _)]
  rw [read,placed g.source.radius hp]
  ring

theorem U_x : ang (world r q v).U p = read r (fun j => y v j/(2*a v j)) p := by
  change ang (read r (length q v)) p = _
  rw [angle_value hp g.sm_length.contDiffAt (value _),read,← g.y_equal]
  · exact (mul_div_cancel_left₀ _ (mul_pos (by norm_num) (a_pos ..)).ne').symm
  exact g.sm_length.contDiffAt

theorem A_R : rad (world r q v).A p = read r (fun j => -exp (-2*length q v j)*u v j) p := by
  change rad (read r (shift r q v)) p = _
  rw [radial_value hp g.sm_shift.contDiffAt (g.Tshift _),read,scale,placed g.source.radius hp]
  field_simp

theorem A_x : ang (world r q v).A p = read r (fun j => scale r q v j*z v j/a v j) p := by
  change ang (read r (shift r q v)) p = _
  rw [angle_value hp g.sm_shift.contDiffAt (value _),read,← g.z_equal]
  · exact (mul_div_cancel_left₀ _ (a_pos ..).ne').symm
  exact g.sm_shift.contDiffAt

theorem α_R :
    rad (world r q v).α p = -2*d v (place r p)*lapse r v (place r p)/p.1 := by
  have ha := g.solve.Ta (p := place r p) (mem_univ _)
  have hl := (ha.div (Tarea (r := r)) (g.pos _).ne').sq
  change rad (read r (lapse r v)) p = _
  rw [radial_value hp g.sm_lapse.contDiffAt hl,lapse]
  have := g.pos (place r p)
  field_simp
  ring

theorem α_x : ang (world r q v).α p =
    2*a v (place r p)*ang (a v) (place r p)/p.1^2 := by
  have ha := value (q := X) (g.solve.sm_a (p := place r p) (mem_univ _))
  have hl := (ha.div (Xarea (r := r)) (g.pos _).ne').sq
  change ang (read r (lapse r v)) p = _
  rw [angle_value hp g.sm_lapse.contDiffAt hl,placed g.source.radius hp]
  unfold ang X
  field_simp
  ring

end Frame

end
end Tidal.AreaWave
