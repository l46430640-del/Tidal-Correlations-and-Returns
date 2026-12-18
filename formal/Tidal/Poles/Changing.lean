import Tidal.Poles.Bound

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

/-! The two polar readings vary indefinitely, even though
they remain in the closed real interval. -/

variable (o : Orbit)

theorem incoming {b : ℝ} (hb : o.a ≤ b) :
    ∃ t, b < t ∧ o.s t = 0 ∧ 0 < o.p t := by
  have he : 0 < o.e b :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos hb))).mp (o.amp_pos hb)
  exact Rigidity.increasing_zero { o with
    a := b
    active := he
    flow := fun t ht => o.flow t (hb.trans ht) }

theorem north_changes (c : ℂ) :
    ¬ ∀ᶠ t in atTop, S (pose o t 0) = c := by
  intro h
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and h)
  obtain ⟨u,hu,hz,hp⟩ := incoming o (hb b le_rfl).1
  have hc : 0 < 1-c.re := by
    rw [← (hb u hu.le).2]
    exact sub_pos.mpr (strict (hb u hu.le).1 hz hp)
  obtain ⟨v,hv⟩ := eventually_atTop.mp ((eventually_ge_atTop b).and
    (o.amplitude.eventually (eventually_gt_atTop (3/(1-c.re)))))
  obtain ⟨t,ht,hs,hp'⟩ := incoming o (hb v (hv v le_rfl).1).1
  obtain ⟨ha,he⟩ := hb t (hv t ht.le).1
  have hd := dS (v := 0) (θ := fun _ => 0) ha (by simp; exact hasDerivAt_const ..)
    (index ha sin_zero).1
  have hconst : HasDerivAt (fun y => S (pose o y 0)) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun y hy => (hb y (hv y hy.le).1).2)
  have hu' := stationary ha hs hp' (hd.unique hconst)
  rw [he,mul_comm] at hu'
  exact (not_lt_of_ge hu') ((div_lt_iff₀ hc).mp (hv t ht.le).2)

theorem reflect (t θ : ℝ) (hs : sin θ = 0) (hc : cos θ = -1) :
    S (pose o t θ) = S (pose o.flip t 0) := by
  have hH : o.flip.h t = o.h t := by simp [Orbit.flip,Orbit.h,H,sinh_neg]
  have hj : o.flip.j t = -o.j t := by simp [Orbit.flip,Orbit.j,sinh_neg]
  have ht : Tides.phase (pose o t θ) = 1 := by
    apply Complex.ext <;> simp [Tides.phase,pose,tilt,spin,hs,hc]
    rw [div_eq_iff (cone_pos _ _).ne']
    simp [cone,hc]
  have ht' : Tides.phase (pose o.flip t 0) = -1 := by
    apply Complex.ext <;> simp [Tides.phase,pose,(Rigidity.north _).1,(Rigidity.north _).2]
  have hm : pencil (data (pose o.flip t 0)) = times (-1) (pencil (data (pose o t θ))) := by
    ext <;> simp only [times,pencil,data,ht,ht'] <;> simp only [pose,hH,hj] <;>
      simp [Orbit.flip,cosh_neg] <;> ring
  simp only [S,Pencil.index,quad,cubic,hm,I,J,minor,times]
  ring

theorem changes {θ : ℝ} (hs : sin θ = 0) (c : ℂ) :
    ¬ ∀ᶠ t in atTop, S (pose o t θ) = c := by
  intro h
  rcases eq_or_eq_neg_of_sq_eq_sq (a := cos θ) (b := 1)
    (by nlinarith [sin_sq_add_cos_sq θ]) with hc|hc
  · apply north_changes o c
    filter_upwards [h] with t ht
    have he : pose o t θ = pose o t 0 := by simp [pose,tilt,spin,cone,hc,hs]
    exact he ▸ ht
  apply north_changes o.flip c
  filter_upwards [h] with t ht
  exact (reflect o t θ hs hc).symm.trans ht

end
end Tidal.Poles
