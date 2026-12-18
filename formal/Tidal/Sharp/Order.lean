import Tidal.Sharp.Lengths

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-- On either outer real interval exactly two radii agree. Once the
two wings have distinct radii, the third must be between them. -/
theorem ordered {I J u v w : ℂ} (h : Split I J u v w) (he : Outside (Pencil.index I J))
    (hlt : ‖v‖ < ‖w‖) : Sorted I J u v w := by
  refine ⟨h,le_of_not_gt fun hv => ?_,le_of_not_gt fun hw => ?_⟩
  · have g : Sorted I J v u w := ⟨h.cycle.flip,hv.le,hlt.le⟩
    exact ((g.criterion.mp he).2.2).elim hlt.ne fun h => hv.ne' h.1
  · have g : Sorted I J w v u := ⟨h.flip.cycle,hlt.le,hw.le⟩
    exact ((g.criterion.mp he).2.2).elim hw.ne fun h => hlt.ne' h.1

theorem measured {u v w : ℂ} {r : Polar} (hr : r.valid)
    (h : Split (quad (data r)) (cubic (data r)) u v w)
    (he : event r) (hlt : ‖v‖ < ‖w‖) :
    0 < ‖v‖ ∧ ‖w‖ = recover (S r)*‖v‖ ∧
      (if passage r then ‖w‖ else ‖v‖) = ‖u‖ := by
  have ho : Outside (S r) := by
    rcases he with hp|hf
    · exact ⟨hp.1,.inl hp.2⟩
    exact ⟨hf.1,.inr hf.2⟩
  have g := ordered h ho hlt
  obtain ⟨hv,_,hc⟩ := g.results ho
  refine ⟨hv,?_,?_⟩
  · let V : Particle.Velocity := ⟨1,0,0,0⟩
    have hu : V.unit := by norm_num [V,Particle.Velocity.unit]
    have hl : (0:ℝ) < 1 := zero_lt_one
    have hm : Spectrum (Boost.rest r 1 V) (factor r 1*u) (factor r 1*v) (factor r 1*w) :=
      fun z => (similar (Boost.orthogonal hu) _ z).trans (full hr hl h z)
    rw [← (recovery hr hl hu he).1,g.ratio_eq (factor_ne hr hl) hm,div_mul_cancel₀ _ hv.ne']
  · split
    · rename_i hp
      exact (hc.resolve_right fun hh =>
        (not_lt_of_ge zero_le_one) (hh.1.trans hp.2)).2.1.symm
    · rename_i hp
      exact (hc.resolve_left fun hh => hp ⟨ho.1,hh.1⟩).2.1.symm

variable {ι : Type} {s : Scale ι} {b : ι → ℝ}
variable {a : ι → Train} {j : ι → ℕ} {C : ℝ} {x : Core s.K} {t θ : ι → ℝ}
variable {h z : s.K} {u v w : ι → ℂ}

theorem on_cut (p : View s a j x t θ h z) (m : Modes s a j x t θ h z b u v w)
    (he : ∀ᶠ i in s.u, event (atPoint a t θ i)) :
    ∀ᶠ i in s.u, ‖w i‖ = recover (S (atPoint a t θ i))*‖v i‖ ∧
      (if passage (atPoint a t θ i) then ‖w i‖ else ‖v i‖) = ‖u i‖ := by
  filter_upwards [p.location,he,read_lt m.low.left m.high.left
    (third_gap p.sweep p.unit)] with i hi he' hh
  exact (measured (pose_valid (active hi) _) (m.split i) he' hh).2

theorem sharp_ratio (e : Epoch s a j C) (p : View s a j x t θ h z)
    (m : Modes s a j x t θ h z b u v w) (he : ∀ᶠ i in s.u, event (atPoint a t θ i)) :
    Fast s b (fun i => recover (S (atPoint a t θ i))-(start a j i).q) := by
  have hp := p.recover he
  have h₀ : 0 < ns (side x.H x.P h z x.β) :=
    ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
      (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  have hq := zero_lt_one.trans p.sweep.ordered
  have hv : Read s (fun i => ‖v i‖^2) (ns (side x.H x.P h z x.β)) := by
    simpa only [Complex.normSq_eq_norm_sq] using m.low.left.normSq
  refine Fast.cancel ?_ ((hp.add p.read_q).mul hv) (mul_pos (add_pos hq hq) h₀).ne'
  apply (m.high.norms.sub (m.low.norms.mul (p.read_q.pow 2))).congr
  filter_upwards [e.control,on_cut p m he,p.location] with i hi hc ht
  have hx : (start a j i).Valid := Finite.valid hi _
  rw [hc.1,wing_ratio (r := atPoint a t θ i) hx (pose_valid (active ht) _)]
  simp only [start]
  ring

theorem sharp_position (e : Epoch s a j C) (p : View s a j x t θ h z)
    (m : Modes s a j x t θ h z b u v w) (he : ∀ᶠ i in s.u, event (atPoint a t θ i)) :
    Fast s b (fun i => position (start a j i) (atPoint a t θ i)) := by
  have hc : ∃ c, Read s (fun i => cut (start a j i) (atPoint a t θ i)) c ∧ 0 < 4-2*c := by
    rcases s.u.em (fun i => passage (atPoint a t θ i)) with h₁|h₂
    · exact ⟨x.α,p.read_α.congr (h₁.mono fun i hi => (if_pos hi).symm),p.sweep.sizes.1⟩
    exact ⟨x.β,p.read_β.congr (h₂.mono fun i hi => (if_neg hi).symm),p.sweep.sizes.2⟩
  obtain ⟨c,hc,hd⟩ := hc
  have hs : Read s (fun i => size (start a j i)) ((2*x.H*x.P)^2) :=
    (((Read.two s).mul p.H).mul p.P).pow 2
  have hu := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero p.pos.ne') p.sweep.nz)
  refine Fast.cancel ?_ (hs.mul ((Read.four s).sub ((Read.two s).mul hc))) (mul_pos hu hd).ne'
  have ha : ∀ᶠ i in s.u,
      ‖wing (start a j i) (atPoint a t θ i) (cut (start a j i) (atPoint a t θ i))‖^2 -
      ‖middle (start a j i) (atPoint a t θ i)‖^2 =
      position (start a j i) (atPoint a t θ i) *
      (size (start a j i)*(4-2*cut (start a j i) (atPoint a t θ i))) := by
    filter_upwards [e.control,p.location] with i hi ht
    exact transverse (Finite.valid hi _) (pose_valid (active ht) _)
  rcases s.u.em (fun i => passage (atPoint a t θ i)) with h₁|h₂
  · apply (m.mid.norms.sub m.high.norms).congr
    filter_upwards [ha,h₁,on_cut p m he] with i hi hp ht
    rw [← hi,← ht.2,if_pos hp,cut,if_pos hp,large]
    ring
  apply (m.mid.norms.sub m.low.norms).congr
  filter_upwards [ha,h₂,on_cut p m he] with i hi hp ht
  rw [← hi,← ht.2,if_neg hp,cut,if_neg hp,small]
  ring

end
end Tidal.Sharp
