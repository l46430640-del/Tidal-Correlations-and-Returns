import Tidal.Uniqueness.Canonical

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}
variable {c : ℝ}

def step (k : ℤ) : Plane := ![(k:ℝ)*(2*π),0]

def shift (d : StateAt) (α β : ℝ) (k : ℤ) : StateAt :=
  ⟨d.x+α,d.y+β,d.m,d.k,d.s+step k⟩

theorem translated (hp : Flight o a p) (k : ℤ) : Flight o a (fun t => p t+step k) := by
  refine ⟨hp.zero,fun t ht => ?_⟩
  convert! (hp.law t ht).add_const (step k) using 1
  simp [drive,step,Sky.force,Sky.slope,Sky.W,mass,Sky.L,Sky.Q,Sky.F,cone]

theorem shift_rule (h0 : o.a = 0) (c : ℝ) (d : StateAt) (α β : ℝ) (k : ℤ) (ht : 0 ≤ t) :
    track o c (shift d α β k) t = track o c d t+step k := by
  have he := (translated (flies h0 (mark o c d.m d.k) d.s) k).eq ht
  rw [path_zero] at he
  exact he.symm

theorem shifted (h0 : o.a = 0) {d e : StateAt} (hd : Ends o c d e)
    (α β : ℝ) (k : ℤ) : Ends o c (shift d α β k) (shift e α β k) := by
  let a := mark o c d.m d.k
  let r := track o c (shift d α β k)
  let p := track o c d
  have he : ∀ t ≥ 0, r t = p t+step k := fun _ ht => shift_rule h0 c d α β k ht
  have hu (t : ℝ) : X o c a r t = X o c a p t ∧ Y o a r t = Y o a p t := by
    have hx : ∀ s ≥ 0, firstRate o c (fun v => r v 0) (velocity o a r) s =
        firstRate o c (fun v => p v 0) (velocity o a p) s := by
      intro s hs
      simp [firstRate,angleRate,rate,velocity,frameAt,he s hs,step,Sky.L,Sky.Q,Sky.W,
        mass,Sky.F,U,V,lapse,root,cone,shear,A₁,base]
    have hy : ∀ s ≥ 0, secondRate o (fun v => r v 0) (velocity o a r) s =
        secondRate o (fun v => p v 0) (velocity o a p) s := by
      intro s hs
      simp [secondRate,angleRate,rate,velocity,frameAt,he s hs,step,Sky.L,Sky.Q,Sky.W,
        mass,Sky.F,V,lapse,root,cone,base]
    unfold X Y primitive
    constructor <;> congr 1 <;> funext s
    · exact hx _ (le_max_left ..)
    exact hy _ (le_max_left ..)
  refine ⟨hd.1,hd.2.1,?_,?_,?_,?_⟩
  · apply (hd.2.2.1.add_const α).congr
    intro t
    change d.x+X o c a p t+α = d.x+α+X o c a r t
    rw [(hu t).1]; ring
  · apply (hd.2.2.2.1.add_const β).congr
    intro t
    change d.y+Y o a p t+β = d.y+β+Y o a r t
    rw [(hu t).2]; ring
  · exact (hd.2.2.2.2.1.add_const (step k 0)).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => congrFun (he _ ht).symm 0)
  change Tendsto (piAt o c d.m d.k r) atTop (𝓝 (e.s 1+0))
  rw [add_zero]
  apply hd.2.2.2.2.2.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [piAt,he t ht,step,A₁,p]

/-- The two cyclic translations are arbitrary. In particular the
statement descends to any fixed period lattice on the Killing orbits. -/
theorem Terminal.torus (h : Terminal o) {d e f g : StateAt}
    (hd : Ends o c d e) (hf : Ends o c f g) (α β : ℝ) (k : ℤ)
    (he : g = shift e α β k) : f = shift d α β k :=
  h.one_to_one (he ▸ hf) (shifted h.zero hd α β k)

theorem torus (h : Tail o C) (h0 : o.a = 0) {d e f g : StateAt}
    (hd : Ends o c d e) (hf : Ends o c f g) (α β : ℝ) (k : ℤ)
    (he : g = shift e α β k) : f = shift d α β k :=
  (Terminal.of_tail h h0).torus hd hf α β k he

theorem initial (h0 : o.a = 0) (c : ℝ) (d : StateAt) :
    let p := track o c d
    let a := mark o c d.m d.k
    d.x+X o c a p 0 = d.x ∧ d.y+Y o a p 0 = d.y ∧
    p 0 0 = d.s 0 ∧ piAt o c d.m d.k p 0 = d.s 1 := by
  have h1 := (connection_zero o c (d.s 0)).1
  have h2 := (connection_zero o c (d.s 0)).2
  rw [h0] at h1 h2
  simp [X,Y,primitive,track,piAt,h1,h2]

theorem Terminal.unique_limit (h : Terminal o) (c : ℝ) (d : StateAt) :
    ∃! e, Ends o c d e := by
  obtain ⟨⟨x,y,m,k,s⟩,he⟩ := h.ends c d
  refine ⟨_,he,?_⟩
  rintro ⟨z,w,n,l,r⟩ hf
  have hs : r = s := by
    ext i
    fin_cases i
    · exact tendsto_nhds_unique hf.2.2.2.2.1 he.2.2.2.2.1
    exact tendsto_nhds_unique hf.2.2.2.2.2 he.2.2.2.2.2
  have hx : z = x := tendsto_nhds_unique hf.2.2.1 he.2.2.1
  have hy : w = y := tendsto_nhds_unique hf.2.2.2.1 he.2.2.2.1
  have hm : n = m := hf.1.symm.trans he.1
  have hk : l = k := hf.2.1.symm.trans he.2.1
  rw [hx,hy,hm,hk,hs]

theorem unique_limit (h : Tail o C) (h0 : o.a = 0) (c : ℝ) (d : StateAt) :
    ∃! e, Ends o c d e := (Terminal.of_tail h h0).unique_limit c d

end
end Tidal.Uniqueness
