import Tidal.Sheets.Smooth

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! Smoothness of the complex index needs only the quadratic
coefficient to be nonzero. No labelling of eigenvalues is used. -/

def input (o : Orbit) (z : ℝ × ℝ) := data (pose o z.2 z.1)
def value (o : Orbit) (z : ℝ × ℝ) := S (pose o z.2 z.1)
def channel (o : Orbit) (z : ℝ × ℝ) := (value o z).im

variable {o : Orbit} {x t : ℝ}

structure Inputs (o : Orbit) (w : ℝ × ℝ) : Prop where
  n : ContDiffAt ℝ ∞ (fun z => (input o z).n) w
  H : ContDiffAt ℝ ∞ (fun z => (input o z).H) w
  D : ContDiffAt ℝ ∞ (fun z => (input o z).D) w
  P : ContDiffAt ℝ ∞ (fun z => (input o z).P) w
  J : ContDiffAt ℝ ∞ (fun z => (input o z).J) w
  C : ContDiffAt ℝ ∞ (fun z => (input o z).C) w
  hue : ContDiffAt ℝ ∞ (fun z => (input o z).t) w

theorem inputs (ht : o.a < t) (x : ℝ) : Inputs o (x,t) := by
  have project {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioi o.a)) :
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => f z.2) (x,t) :=
    (h.contDiffAt (Ioi_mem_nhds ht)).comp _ contDiffAt_snd
  have cast {f : ℝ × ℝ → ℝ} (h : ContDiffAt ℝ ∞ f (x,t)) :
      ContDiffAt ℝ ∞ (fun z => (f z:ℂ)) (x,t) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
  have h := regular o
  have hs := project h.s
  have hr := project h.R
  refine ⟨cast (project h.n),cast (project h.H),cast ((project h.φ).sqrt (o.φpos ht.le).ne'),
    cast (project h.p),cast (hr.mul hs.sinh),cast (hr.mul hs.cosh),?_⟩
  have hθ : ContDiffAt ℝ ∞ Prod.fst (x,t) := contDiffAt_fst
  have hd := hs.cosh.sub (hθ.cos.mul hs.sinh)
  have hv := (cone_pos (o.s t) x).ne'
  have hi := cast (hθ.sin.div hd hv)
  have he := cast ((hs.sinh.sub (hθ.cos.mul hs.cosh)).div hd hv)
  have hu : (fun z => (input o z).t) = fun z => ((input o z).t.re:ℂ)+
      ((input o z).t.im:ℂ)*Complex.I := funext fun _ => (Complex.re_add_im _).symm
  rw [hu]
  exact he.add (hi.mul contDiffAt_const)

theorem polynomial {w : ℝ × ℝ} (h : Inputs o w) :
    ContDiffAt ℝ ∞ (fun z => quad (input o z)) w ∧
    ContDiffAt ℝ ∞ (fun z => cubic (input o z)) w := by
  obtain ⟨hn,hh,hd,hp,hj,hc,ht⟩ := h
  have e := (hj.pow 2).add (hp.pow 2)
  have hxx : ContDiffAt ℝ ∞ (fun z => (pencil (input o z)).xx) w := by
    simp only [pencil]
    fun_prop
  have hxy : ContDiffAt ℝ ∞ (fun z => (pencil (input o z)).xy) w := by
    simp only [pencil]
    fun_prop
  have hyy : ContDiffAt ℝ ∞ (fun z => (pencil (input o z)).yy) w := by
    simp only [pencil]
    fun_prop
  have hbb := (e.mul ht).sub (((contDiffAt_const (c := (2:ℂ))).mul hp).mul hn)
  have hyb := hd.neg.mul hp
  have hxb := hd.mul hj
  have hm := (hyy.mul hbb).sub (hyb.pow 2)
  exact ⟨(((hxx.pow 2).sub hm).add (hxy.pow 2)).add (hxb.pow 2),
    (((hxx.mul hm).add (((contDiffAt_const.mul hxy).mul hxb).mul hyb)).sub
      ((hxy.pow 2).mul hbb)).sub ((hxb.pow 2).mul hyy)⟩

theorem regular_value (ht : o.a < t) (hi : quad (data (pose o t x)) ≠ 0) :
    ContDiffAt ℝ ∞ (value o) (x,t) := by
  obtain ⟨ha,hb⟩ := polynomial (inputs ht x)
  have hd : 4 * quad (input o (x,t))^3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hi)
  have him := ((contDiffAt_const (c := (4:ℂ))).mul (ha.pow 3)).inv hd
  unfold value S Pencil.index
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul (hb.pow 2)).mul him

end
end Tidal.Sheets
