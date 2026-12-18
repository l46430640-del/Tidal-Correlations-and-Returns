import Tidal.Liouville.Labels

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

open Metric

/-! To vary the inverse with the momenta, keep the image of a
small circle away from the terminal point. A connected ball on
the terminal side cannot cross this image. -/

theorem inverse_continuous (e : Plane → Plane ≃ₜ Plane)
    (hc : Continuous (fun z : Launch => e z.1 z.2)) :
    Continuous (fun z : Launch => (e z.1).symm z.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨m,y⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let p := (e m).symm y
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp
    ((e m).symm.continuous.continuousAt (x := y)) ε he
  let W := {z : Launch | r/2 < dist (e z.1 z.2) y}
  have hw : IsOpen W := isOpen_lt continuous_const (hc.dist continuous_const)
  have hsub : {m} ×ˢ sphere p ε ⊆ W := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    obtain rfl : m = u := (mem_singleton_iff.mp hu).symm
    change r/2 < dist (e m x) y
    apply (half_lt_self hr).trans_le
    by_contra! hs
    have hh := hb hs
    rw [Homeomorph.symm_apply_apply] at hh
    exact (mem_sphere.mp hx).not_lt hh
  obtain ⟨U,V,ho,_,hu,hv,hW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere p ε) hw hsub
  have hm : Tendsto (fun z : Launch => e z.1 p) (𝓝 (m,y)) (𝓝 y) := by
    have ht := (hc.comp (continuous_fst.prodMk (continuous_const (y := p)))).tendsto (m,y)
    simpa [p,Function.comp_def] using ht
  filter_upwards [(continuous_fst.tendsto ((m,y) : Launch)).eventually
    (ho.mem_nhds (hu (mem_singleton m))),hm.eventually (ball_mem_nhds _ (half_pos hr)),
    (continuous_snd.tendsto ((m,y) : Launch)).eventually (ball_mem_nhds _ (half_pos hr))]
    with z hz ha hb'
  by_contra! hn
  have hf : Continuous fun v => dist ((e z.1).symm v) p := by fun_prop
  obtain ⟨v,hv',hd⟩ := (convex_ball y (r/2)).isPreconnected.intermediate_value₂
    ha hb' hf.continuousOn continuousOn_const (by simpa using he.le) hn
  have ht : r/2 < dist (e z.1 ((e z.1).symm v)) y :=
    hW (show (z.1,(e z.1).symm v) ∈ U ×ˢ V from ⟨hz,hv (mem_sphere.mpr hd)⟩)
  rw [Homeomorph.apply_symm_apply] at ht
  exact ht.asymm (mem_ball.mp hv')

theorem joint_inverse {o : Orbit} {c : ℝ} (hc : Continuous (transfer o c))
    (hp : ∀ a, ∃ e : Plane ≃ₜ Plane, (e : Plane → Plane) = endpoint o a) :
    ∃ E : Launch ≃ₜ Launch, (E : Launch → Launch) = transfer o c := by
  choose e he using fun m => hp (label c m)
  have eq (z : Launch) : transfer o c z = (z.1,e z.1 z.2) :=
    Prod.ext rfl (congrFun (he z.1).symm z.2)
  have h : Continuous (fun z : Launch => e z.1 z.2) :=
    hc.snd.congr fun z => congrArg Prod.snd (eq z)
  let g : Launch → Launch := fun z => (z.1,(e z.1).symm z.2)
  have hl : Function.LeftInverse g (transfer o c) := by intro z; rw [eq]; simp [g]
  have hr : Function.RightInverse g (transfer o c) := by intro z; rw [eq]; simp [g]
  exact ⟨⟨⟨transfer o c,g,hl,hr⟩,hc,continuous_fst.prodMk (inverse_continuous e h)⟩,rfl⟩

end
end Tidal.Liouville
