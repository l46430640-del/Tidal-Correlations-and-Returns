import Tidal.Domain.System

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! The exact metric solves the diagonal transport equations.
The spatial drift v may be arbitrary and need not be constant. -/

def drift (p : Polar) (v : ℝ) : Polar :=
  { p.flow with h := p.flow.h+v*p.turn.h, ζ := p.flow.ζ+v*p.turn.ζ }

variable {o : Orbit} {t v : ℝ} {θ : ℝ → ℝ}

theorem moving (ht : o.a ≤ t) (hθ : HasDerivAt θ (v*o.R t) t) :
    Differentiates (fun s => pose o s (θ s)) (drift (pose o t (θ t)) v) t := by
  have h := temporal ht (θ t)
  refine ⟨h.n,h.H,h.D,h.P,h.J,h.C,?_,?_⟩
  · convert! dtilt (o.flow t ht).hs hθ using 1
    simp only [drift,Polar.turn,Polar.flow,bend_eq]
    simp only [pose]
    ring
  · convert! dspin (o.flow t ht).hs hθ using 1
    simp only [drift,Polar.turn,Polar.flow,bend_eq]
    simp only [pose]
    ring

/-- The four characteristic variables of the wave component. -/
def waves (p : Polar) : Fin 4 → ℝ :=
  ![(-p.P*p.h-p.J*p.ζ)/p.n,(-p.P*p.h+p.J*p.ζ)/p.n,
    (-p.J*p.h+p.P*p.ζ)/p.n,(-p.J*p.h-p.P*p.ζ)/p.n]

def change (p f : Polar) : Fin 4 → ℝ :=
  let a := -(f.P*p.h+p.P*f.h)
  let b := -(f.J*p.h+p.J*f.h)
  let c := -(f.J*p.ζ+p.J*f.ζ)
  let d := f.P*p.ζ+p.P*f.ζ
  fun i => (![a+c,a-c,b+d,b-d] i - f.n*waves p i)/p.n

theorem quotient {a b : ℝ → ℝ} {u w : ℝ} (ha : HasDerivAt a u t)
    (hb : HasDerivAt b w t) (hn : 0 < b t) :
    HasDerivAt (fun s => a s/b s) ((u-w*(a t/b t))/b t) t := by
  convert! ha.div hb hn.ne' using 1
  field_simp

theorem wave_change {p : ℝ → Polar} {f : Polar} (h : Differentiates p f t)
    (hn : 0 < (p t).n) (i : Fin 4) :
    HasDerivAt (fun s => waves (p s) i) (change (p t) f i) t := by
  have a := (h.P.neg.mul h.h)
  have b := (h.J.neg.mul h.h)
  have c := (h.J.mul h.ζ)
  have d := (h.P.mul h.ζ)
  fin_cases i
  · convert! quotient (a.sub c) h.n hn using 1
    simp [change,waves]
    ring
  · convert! quotient (a.add c) h.n hn using 1
    simp [change,waves]
    ring
  · convert! quotient (b.add d) h.n hn using 1
    simp [change,waves]
    ring
  · convert! quotient (b.sub d) h.n hn using 1
    simp [change,waves]
    ring

def index (i : Fin 4) : Fin 10 := ⟨i.val+2,by omega⟩

theorem wave_eq (p : Polar) (φ f q a b : ℝ) (i : Fin 4) :
    encode p.rates φ f q a b (index i) = waves p i := by
  fin_cases i <;> norm_num [encode,Polar.rates,pack,index,waves] <;> ring

set_option maxHeartbeats 900000 in
theorem wave_rhs {p : Polar} (hn : 0 < p.n) (R f q a b : ℝ) (i : Fin 4) :
    change p (drift p (speed (index i))) i =
      p.n*reaction R (encode p.rates (p.D^2) f q a b) (index i) := by
  fin_cases i <;>
    simp [Matrix.cons_val,change,drift,waves,speed,index,Polar.flow,Polar.turn,Polar.bend,
      reaction,encode,Polar.rates,pack] <;> field_simp <;> ring

theorem twist_rhs {p : Polar} (hp : p.valid) (R f q a b : ℝ) :
    (4*p.n-2*p.H)*p.D^2 =
      p.n*reaction R (encode p.rates (p.D^2) f q a b) 1 := by
  obtain ⟨hn,he,hh⟩ := hp
  simp [Matrix.cons_val,reaction,encode,pack,Polar.rates]
  field_simp
  ring_nf
  linarith only [congrArg (fun t => p.D^2*t) he,
    congrArg (fun t => (p.P^2+p.J^2)*p.D^2*t) hh]

theorem wave_track (ht : o.a ≤ t) (c x : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => radial o c (s,ray o (speed (index i)) t x s) (index i))
      (o.n t*reaction (o.R t) (radial o c (t,x)) (index i)) t := by
  have he := moving ht (tangent ht (speed (index i)) t x)
  have hw := wave_change he (o.npos ht) i
  have hr := wave_rhs (p := pose o t x) (o.npos ht) (o.R t) (cone (o.s t) x)
    (shear o c t x) (A₁ o c t x) (A₂ o t) i
  rw [show (pose o t x).D^2 = o.φ t from sq_sqrt (o.φpos ht).le] at hr
  rw [at_tip,hr] at hw
  simp only [radial,wave_eq]
  exact hw

theorem radial_track (o : Orbit) (c : ℝ) : Tracks o (radial o c) := by
  rintro ⟨t,x⟩ ht i
  change o.a ≤ t at ht
  have hp := o.npos ht
  have he := o.flow _ ht
  have hf : ∀ i, speed i = 0 → HasDerivAt (fun s => radial o c (s,x) i)
      (o.n t*reaction (o.R t) (radial o c (t,x)) i) t →
      HasDerivAt (fun s => radial o c (s,ray o (speed i) t x s) i)
        (o.n t*reaction (o.R t) (radial o c (t,x)) i) t := by
    intro j hv hj
    simpa only [hv,ray,zero_mul,add_zero] using hj
  dsimp only
  fin_cases i
  · refine hf 0 rfl ?_
    convert! (hasDerivAt_const t (1:ℝ)).div he.hn hp.ne' using 1
    simp [radial,reaction,encode,pack,pose,Polar.rates]
    field_simp
  · refine hf 1 rfl ?_
    convert! he.hφ using 1
    have hr := twist_rhs (pose_valid ht x) (o.R t) (cone (o.s t) x)
      (shear o c t x) (A₁ o c t x) (A₂ o t)
    rw [show (pose o t x).D^2 = o.φ t from sq_sqrt (o.φpos ht).le] at hr
    exact hr.symm
  · exact wave_track ht c x 0
  · exact wave_track ht c x 1
  · exact wave_track ht c x 2
  · exact wave_track ht c x 3
  · refine hf 6 rfl ?_
    convert! dcone he.hs (hasDerivAt_const t x) using 1
    have hc := cone_pos (o.s t) x
    simp [radial,reaction,encode,pack,pose,Polar.rates,Matrix.cons_val,tilt]
    field_simp
  · refine hf 7 rfl ?_
    convert! dq ht c x using 1
    have hu := root_pos (o.s t) x
    simp [radial,reaction,encode,pack,pose,Polar.rates,Matrix.cons_val,V,U]
    rw [← root_sq]
    field_simp
  · refine hf 8 rfl ?_
    convert! dA₁ ht c x using 1
    simp [radial,reaction,encode,pack,pose,Polar.rates,Matrix.cons_val]
    field_simp
  · refine hf 9 rfl ?_
    convert! dA₂ ht using 1
    simp [radial,reaction,encode,pack,pose,Polar.rates,Matrix.cons_val]
    field_simp

theorem radial_cont (o : Orbit) (c t x : ℝ) :
    ContinuousOn (radial o c) (coneAt o t x) := by
  have hv {f : ℝ → ℝ} (h : ∀ u, o.a ≤ u → DifferentiableAt ℝ f u) :
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (coneAt o t x) :=
    fun _ hp => ((h _ hp.1.1).continuousAt.comp continuousAt_fst).continuousWithinAt
  have hn := hv (f := o.n) fun u hu => (o.flow u hu).hn.differentiableAt
  have hp := hv (f := o.p) fun u hu => (o.flow u hu).hp.differentiableAt
  have hr := hv (f := o.R) fun u hu => (o.flow u hu).hR.differentiableAt
  have hs := hv (f := o.s) fun u hu => (o.flow u hu).hs.differentiableAt
  have hd := hv (f := o.φ) fun u hu => (o.flow u hu).hφ.differentiableAt
  have hh := hv (f := o.h) fun _ hu => (o.dh hu).differentiableAt
  have ha := hv (f := meanA o c) fun u hu => by
    have h1 : ContinuousOn o.h (Ici o.a) := fun _ ht =>
      (o.dh ht).continuousAt.continuousWithinAt
    have h2 : ContinuousOn o.φ (Ici o.a) := fun _ ht =>
      (o.flow _ ht).hφ.continuousAt.continuousWithinAt
    unfold meanA
    exact (primitive_deriv (by fun_prop) hu).differentiableAt
  have hb := hv (f := waveA o) fun u hu =>
    (primitive_deriv (show ContinuousOn (fun t => o.p t*o.φ t) (Ici o.a) from
      fun _ ht => (((o.flow _ ht).hp.mul (o.flow _ ht).hφ).continuousAt.continuousWithinAt))
      hu).differentiableAt
  have h0 : ∀ p ∈ coneAt o t x, o.n p.1 ≠ 0 := fun p h => (o.npos h.1.1).ne'
  have hc : ContinuousOn (fun p : ℝ × ℝ => cone (o.s p.1) p.2) (coneAt o t x) := by
    unfold cone
    fun_prop
  have hi : ContinuousOn (fun p : ℝ × ℝ => tilt (o.s p.1) p.2) (coneAt o t x) := by
    unfold tilt
    exact ContinuousOn.div (by fun_prop) hc (fun _ _ => (cone_pos ..).ne')
  have hj : ContinuousOn (fun p : ℝ × ℝ => spin (o.s p.1) p.2) (coneAt o t x) := by
    unfold spin
    exact ContinuousOn.div (by fun_prop) hc (fun _ _ => (cone_pos ..).ne')
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> simp [radial,encode,pack,pose,Polar.rates,Matrix.cons_val,Orbit.j,shear,A₁,A₂] <;>
    fun_prop (disch := exact h0)

end
end Tidal.Domain
