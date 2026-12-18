import Tidal.Uniqueness.Travel

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! Work in lifted spatial coordinates. A terminal state consists
of the positions, the Killing momenta and the canonical transverse
momentum, not the momentum relative to the connection. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}
variable {c m k : ℝ}

def piAt (o : Orbit) (c m k : ℝ) (p : ℝ → Plane) (t : ℝ) :=
  p t 1+A₁ o c t (p t 0)*m+A₂ o t*k

theorem canonical (hp : Flight o (mark o c m k) p) (ht : 0 ≤ t) (d : Frame.Vector)
    (hd : d.o = 0) :
    let u := velocity o (mark o c m k) p
    let x := fun s => p s 0
    metricAt o c t (x t) (direction o c x u t) d =
      rate o x u t*(d.x*m+d.y*k+d.b*piAt o c m k p t) := by
  have hx := hp.zero.le.trans ht
  have he := hp.projects.frame ht c
  have hu := U_pos o t (p t 0)
  have hv := V_pos hx (p t 0)
  have hb := base_pos hx (p t 0)
  simp only [metricAt,Frame.inner,he]
  simp only [values,hd,Velocity.atAxis,velocity,frameAt,piAt,Sky.L,shear_eq]
  simp only [mark]
  field_simp
  ring

def X (o : Orbit) (c : ℝ) (a : Mark) (p : ℝ → Plane) :=
  primitive 0 (firstRate o c (fun t => p t 0) (velocity o a p))

def Y (o : Orbit) (a : Mark) (p : ℝ → Plane) :=
  primitive 0 (secondRate o (fun t => p t 0) (velocity o a p))

theorem Terminal.cyclic_limits (h : Terminal o) (hp : Flight o a p) (c : ℝ) {l : ℝ}
    (hl : Tendsto (horizon o) atTop (𝓝 l)) :
    (∃ x, Tendsto (X o c a p) atTop (𝓝 x) ∧ ∀ t ≥ 0,
      |X o c a p t-x| ≤ firstBound o c*(l-horizon o t)) ∧
    (∃ y, Tendsto (Y o a p) atTop (𝓝 y) ∧ ∀ t ≥ 0,
      |Y o a p t-y| ≤ secondBound o*(l-horizon o t)) := by
  have hv := hp.projects
  constructor
  · exact h.bound hl fun t ht =>
      ⟨_,primitive_deriv (fun _ hs => (hv.cyclic hs c).continuousWithinAt) ht,
        (cyclic_le hv ht c).1⟩
  exact h.bound hl fun t ht =>
    ⟨_,primitive_deriv (fun _ hs => (hv.planar hs).continuousWithinAt) ht,
      (cyclic_le hv ht c).2⟩

structure StateAt where
  x : ℝ
  y : ℝ
  m : ℝ
  k : ℝ
  s : Plane

def track (o : Orbit) (c : ℝ) (d : StateAt) :=
  path o (mark o c d.m d.k) d.s

def Ends (o : Orbit) (c : ℝ) (d e : StateAt) :=
  let p := track o c d
  let a := mark o c d.m d.k
  d.m = e.m ∧ d.k = e.k ∧
  Tendsto (fun t => d.x+X o c a p t) atTop (𝓝 e.x) ∧
  Tendsto (fun t => d.y+Y o a p t) atTop (𝓝 e.y) ∧
  Tendsto (fun t => p t 0) atTop (𝓝 (e.s 0)) ∧
  Tendsto (piAt o c d.m d.k p) atTop (𝓝 (e.s 1))

theorem Terminal.ends (h : Terminal o) (c : ℝ) (d : StateAt) :
    ∃ e, Ends o c d e := by
  let a := mark o c d.m d.k
  let p := track o c d
  have hp : Flight o a p := flies h.zero _ _
  obtain ⟨z,hz⟩ := h.light
  obtain ⟨⟨l,hl,_⟩,r,hr,_⟩ := h.cyclic_limits hp c hz
  let q := endpoint o a d.s
  have hq : Tendsto p atTop (𝓝 q) := h.arrives a d.s
  have hx := tendsto_pi_nhds.mp hq 0
  obtain ⟨⟨b,hb⟩,hv⟩ := A_limit h.decay h.zero c (q 0)
  refine ⟨⟨d.x+l,d.y+r,d.m,d.k,![q 0,q 1+b*d.m+2*o.n o.a*d.k]⟩,rfl,rfl,hl.const_add _,
    hr.const_add _,hx,?_⟩
  exact ((tendsto_pi_nhds.mp hq 1).add ((hb hx).mul_const d.m)).add (hv.mul_const d.k)

theorem Terminal.recovered (h : Terminal o) {d e : StateAt} (he : Ends o c d e)
    {b : ℝ} (hb : Tendsto (fun t => A₁ o c t (track o c d t 0)) atTop (𝓝 b)) :
    endpoint o (mark o c d.m d.k) d.s = ![e.s 0,e.s 1-b*d.m-2*o.n o.a*d.k] := by
  have hv := (A_limit h.decay h.zero c (e.s 0)).2
  have hl := ((he.2.2.2.2.2.sub (hb.mul_const d.m)).sub (hv.mul_const d.k))
  refine tendsto_nhds_unique (h.arrives _ _) (tendsto_pi_nhds.mpr ?_)
  intro i
  fin_cases i
  · exact he.2.2.2.2.1
  apply hl.congr
  intro t
  change piAt o c d.m d.k (track o c d) t - _ - _ = track o c d t 1
  unfold piAt
  ring

theorem Terminal.one_to_one (h : Terminal o) {d f e : StateAt}
    (hd : Ends o c d e) (hf : Ends o c f e) : d = f := by
  obtain ⟨x,y,m,k,s⟩ := d
  obtain ⟨x',y',m',k',s'⟩ := f
  have em : m = m' := hd.1.trans hf.1.symm
  have ek : k = k' := hd.2.1.trans hf.2.1.symm
  subst m' k'
  obtain ⟨⟨b,hb⟩,_⟩ := A_limit h.decay h.zero c (e.s 0)
  have es : s = s' := h.faithful (mark o c m k)
    ((h.recovered hd (hb hd.2.2.2.2.1)).trans (h.recovered hf (hb hf.2.2.2.2.1)).symm)
  subst s'
  have ex := hd.2.2.1.sub hf.2.2.1
  have ey := hd.2.2.2.1.sub hf.2.2.2.1
  simp only [track,add_sub_add_right_eq_sub,sub_self] at ex ey
  have hx : x = x' := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ex)
  have hy : y = y' := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ey)
  rw [hx,hy]

end
end Tidal.Uniqueness
