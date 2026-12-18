import Tidal.Poles.Real

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

/-! A polar normal is a geodesic with no magnetic signal.
The quadratic trace of the Weyl matrix there never vanishes. -/

def normal : Velocity := ⟨1,0,0,0⟩

variable {o : Orbit} {t θ : ℝ}

theorem geodesic (h0 : o.a = 0) (hs : sin θ = 0) :
    Geodesic o (fun _ => θ) (fun _ => normal) := by
  refine ⟨h0,fun _ _ => by norm_num [Velocity.unit,normal],?_,?_⟩
  · intro t _
    simpa [normal] using hasDerivAt_const t θ
  intro t _ i
  have h : acceleration (pose o t θ).rates normal i = 0 := by
    cases i <;> simp [acceleration,contract,normal,Velocity.atAxis,gamma,pose,Polar.rates,spin,hs]
  rw [h,zero_div]
  exact hasDerivAt_const ..

theorem no_magnetic {r : Polar} (hr : r.valid) (hz : r.ζ = 0) (i j : Fin 3) :
    magnetic r.jet i j = 0 := by
  rw [(Polar.equations hr).magnetic]
  fin_cases i <;> fin_cases j <;>
    simp [Sym.entry,Frame.M,Polar.jet,Polar.diff,Polar.turn,Polar.rates,hz]

def polarInput (r : Polar) : Input ℝ :=
  ⟨r.n,r.H,r.D,r.P,r.J,r.C,r.h⟩

theorem input {r : Polar} (hz : r.ζ = 0) :
    quad (data r) = ((quad (polarInput r):ℝ):ℂ) ∧
    cubic (data r) = ((cubic (polarInput r):ℝ):ℂ) := by
  have hp : Tides.phase r = (r.h:ℂ) := by simp [Tides.phase,hz]; rfl
  simp only [quad,cubic,I,J,minor,pencil,data,polarInput,hp]
  push_cast
  exact ⟨rfl,rfl⟩

theorem positive (ht : o.a ≤ t) (θ : ℝ) :
    0 < quad (polarInput (pose o t θ)) := by
  let m := pencil (polarInput (pose o t θ))
  have he : 0 < o.e t := (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have hp : 0 < m.xb^2+m.yb^2 := by
    have hh := mul_pos (o.φpos ht) he
    simp only [m,pencil,polarInput,pose,mul_pow,neg_sq,sq_sqrt (o.φpos ht).le]
    unfold Orbit.e at hh
    linarith only [hh]
  have ht' : square m = 2*I m := twice (trace _)
  unfold square at ht'
  change 0 < I m
  linarith only [ht',hp,sq_nonneg m.xx,sq_nonneg m.yy,sq_nonneg m.bb,sq_nonneg m.xy]

theorem index (ht : o.a ≤ t) (hs : sin θ = 0) :
    quad (data (pose o t θ)) ≠ 0 ∧ (S (pose o t θ)).im = 0 ∧
      (S (pose o t θ)).re ∈ Icc (0:ℝ) 1 := by
  have hz : (pose o t θ).ζ = 0 := by simp [pose,spin,hs]
  obtain ⟨hi,hj⟩ := input hz
  have hp := positive ht θ
  have he : S (pose o t θ) = (Pencil.index (quad (polarInput (pose o t θ)))
      (cubic (polarInput (pose o t θ))) : ℝ) := by
    rw [S,hi,hj,Pencil.index,Pencil.index]
    push_cast
    rfl
  rw [he,hi,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨Complex.ofReal_ne_zero.mpr hp.ne',rfl,interval (trace _) hp⟩

theorem quiet (ht : o.a ≤ t) (hs : sin θ = 0) :
    (∀ i j, magnetic (pose o t θ).jet i j = 0) ∧ ¬ event (pose o t θ) := by
  obtain ⟨_,_,hl,hr⟩ := index ht hs
  exact ⟨no_magnetic (pose_valid ht _) (by simp [pose,spin,hs]),
    fun h => h.elim (fun e => hl.not_gt e.2) (fun e => hr.not_gt e.2)⟩

end
end Tidal.Poles
