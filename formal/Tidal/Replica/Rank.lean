import Tidal.Replica.Independent
import Tidal.Replica.Chart
import Tidal.Geometry.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

namespace Reference

theorem back (h : p ∈ r.region s) :
    s.scalar p = ((r.units s:ℂ)^4) * Rigidity.scalar r.o (r.pull p) := by
  have ha := in_region h
  have hi : r.site (r.time p.1) p.2 = p := by rw [site,right ha.1.le]
  have he := ha.2.scalar
  rw [hi] at he
  exact he

theorem forward (ha : r.o.a < p.1) (h : r.push p ∈ r.region s) :
    Rigidity.scalar r.o p = (((r.units s)^4)⁻¹:ℝ) * s.scalar (r.push p) := by
  have hn : (r.units s:ℂ) ≠ 0 := by exact_mod_cast (r.positive s).ne'
  rw [back h,pull_push ha.le,Complex.ofReal_inv,Complex.ofReal_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

theorem independence (ha : r.o.a < p.1) (h : r.push p ∈ r.region s)
    (hr : LinearIndependent ℝ ![fderiv ℝ (fun q => (Rigidity.scalar r.o q).re) p,
      fderiv ℝ (fun q => (Rigidity.scalar r.o q).im) p]) :
    LinearIndependent ℝ ![fderiv ℝ (fun q => (s.scalar q).re) (r.push p),
      fderiv ℝ (fun q => (s.scalar q).im) (r.push p)] := by
  have hd := s.smooth_scalar.differentiable (by simp) (r.push p)
  have he := smooth_push ha.le (r := r)
  have hv : ∀ᶠ z in 𝓝 p, Rigidity.scalar r.o z =
      (((r.units s)^4)⁻¹:ℝ) * s.scalar (r.push z) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ha),
      he.continuousAt.eventually (isOpen_interior.mem_nhds h)] with z hz hu
    exact forward hz hu
  refine independent (c := ((r.units s)^4)⁻¹) he
    (Complex.reCLM.differentiableAt.comp _ hd) (Complex.imCLM.differentiableAt.comp _ hd)
    ?_ ?_ hr
  · filter_upwards [hv] with z hz
    simp only [Function.comp_apply,hz,Complex.re_ofReal_mul]
  filter_upwards [hv] with z hz
  simp only [Function.comp_apply,hz,Complex.im_ofReal_mul]

theorem rank (r : Reference) (s : Model) :
    Rigidity.Rank (r.region s) (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) := by
  obtain ⟨V,hv,ho,hc,hi⟩ := Rigidity.inhomogeneous r.o
  refine ⟨r.region s ∩ r.pull ⁻¹' V,inter_subset_left,
    isOpen_interior.inter (ho.preimage r.continuous_pull),?_,?_⟩
  · intro z hz
    have ha := (in_region hz).1
    have he := push_pull ha.le
    have hr := open_pull ha
    have hd := (smooth_push hr.le).continuousAt
    have hf : ∃ᶠ q in 𝓝 (r.pull z), q ∈ V := mem_closure_iff_frequently.mp (hc hr)
    have hg : ∀ᶠ q in 𝓝 (r.pull z), r.push q ∈ r.region s :=
      hd.eventually (isOpen_interior.mem_nhds (he.symm ▸ hz))
    rw [mem_closure_iff_frequently]
    intro h
    obtain ⟨q,hq,hu,hq'⟩ := (hf.and_eventually (hg.and
      (hd.eventually (by rwa [he])))).exists
    exact hq' ⟨hu,show r.pull (r.push q) ∈ V by rw [pull_push (le_of_lt (hv hq))]; exact hq⟩
  rintro z ⟨hz,hz'⟩
  have ha := (in_region hz).1
  have he := push_pull ha.le
  have ht := independence (open_pull ha) (s := s) (by rwa [he]) (hi _ hz')
  rwa [he] at ht

end Reference

end
end Tidal.Replica
