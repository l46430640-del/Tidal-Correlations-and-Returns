import Tidal.Passage.Level
import Tidal.Passage.Reading

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

theorem peak (h : Band a i) (ha : sin θ ≠ 0) (hh : |Taub.offset θ| < width a i) :
    Peak a i (Zoom.pivot a i θ) θ := by
  obtain ⟨ht,hx⟩ := h.section_spec (x := -Taub.offset θ) (by rw [abs_neg]; exact hh.le)
  exact ⟨ht,ha,hh,show Taub.ξ (a.o.s (sectionAt a i (-Taub.offset θ))) θ = 0 by
    rw [Taub.ξ,hx,neg_add_cancel]⟩

theorem peaks (a : Train) (ha : sin θ ≠ 0) :
    ∀ᶠ i in atTop, Peak a i (Zoom.pivot a i θ) θ := by
  filter_upwards [bands a,(tall a).eventually (eventually_gt_atTop |Taub.offset θ|)]
    with i hi hh using peak hi ha hh

theorem uniformly (a : Train) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ θ : ℝ, δ ≤ |sin θ| → Peak a i (Zoom.pivot a i θ) θ := by
  filter_upwards [bands a,(tall a).eventually (eventually_gt_atTop (log (2/δ)))]
    with i hi hh θ hs
  have ha := abs_pos.mp (hd.trans_le hs)
  refine peak hi ha (lt_of_le_of_lt ?_ hh)
  rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀' hd]
  have hl := (Taub.shift ha).1
  have hu : exp |Taub.offset θ| ≤ 2*cosh (Taub.offset θ) := by
    rw [← cosh_abs (Taub.offset θ),cosh_eq]
    linarith only [exp_pos (-|Taub.offset θ|)]
  exact (mul_le_mul hs hu (exp_pos _).le (abs_nonneg _)).trans_eq (by linarith only [hl])

namespace Peak
variable (h : Peak a i t θ)
include h

theorem location : t ∈ Ioo (incoming a i) (outgoing a i) := by
  have hs : |a.o.s t| < width a i := by
    rw [eq_neg_of_add_eq_zero_left h.middle,abs_neg]
    exact h.inside
  obtain ⟨hl,hr⟩ := abs_lt.mp ((abs_dir a i _).trans_lt hs)
  exact ⟨Surge.oriented h.left.1.arc h.arc (h.edges.1.trans_lt hl),
    Surge.oriented h.arc h.right.1.arc (hr.trans_eq h.edges.2.symm)⟩

theorem unique (hu : u ∈ arc a i) : U a.o u θ^2 = 1/|sin θ| ↔ u = t := by
  rw [Taub.length_sq,(Taub.maximum h.away _).2]
  exact ⟨fun he => (Surge.sweep a i).injOn hu h.arc
    (congrArg (dir a i*·) (add_right_cancel (he.trans h.middle.symm))),fun he => he.symm ▸ h.middle⟩

theorem strict :
    let f := fun u => U a.o u θ
    (∀ u, f u ≤ f t) ∧ HasDerivAt f 0 t ∧
    HasDerivAt (deriv f) (-a.o.p t^2/2*f t) t ∧ -a.o.p t^2/2*f t < 0 := by
  have hs : a.o.a < t := by
    have hz := h.start
    have hl : a.z (i-1) < beginAt a i := by
      rw [beginAt,if_neg hz.ne']; exact (top a _).1.1
    exact ((a.starts _).trans_lt hl).trans_le h.arc.1
  have hd := du h.active θ
  simp only [pose,Polar.rates,h.tilt_zero,mul_zero,zero_div,zero_mul] at hd
  have hx : HasDerivAt (fun u => tilt (a.o.s u) θ) (a.o.p t) t := by
    have hz : spin (a.o.s t) θ^2 = 1 := by rw [← sq_abs,h.spin_one,one_pow]
    simpa only [hz,mul_one,zero_mul,zero_div,add_zero] using
      dtilt (a.o.flow _ h.active).hs (hasDerivAt_const t θ)
  refine ⟨fun u => ?_,hd,?_,mul_neg_of_neg_of_pos (by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero h.nz)) two_pos) (U_pos ..)⟩
  · apply le_of_sq_le_sq _ (U_pos ..).le
    rw [Taub.length_sq,Taub.length_sq]
    exact (Taub.peak h.away h.active h.nz h.middle).2.1 u
  have hf := ((((a.o.flow _ h.active).hp.neg.mul hx).div_const 2).mul hd)
  simp only [h.tilt_zero,mul_zero,zero_add,Pi.neg_apply,neg_mul,← sq,add_zero] at hf
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [le_mem_nhds hs] with u hu
  rw [(du hu θ).deriv]
  simp only [pose,Polar.rates,Pi.mul_apply,neg_mul]

end Peak

end
end Tidal.Passage
