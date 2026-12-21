import Tidal.Photon.Segments

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {s d : ℝ → ℝ} {u : unitInterval} {e : Background}

theorem segment (h : Travel o l) (j : Schedule s d) (hb : 0 < b)
    (hh : Tendsto (horizon o ∘ s) atTop (𝓝 b))
    (he : Tendsto (sky o c b a ∘ s) atTop (𝓝 e))
    (hu : Tendsto (dial o l ∘ s) atTop (𝓝 u.val)) :
    ∃ L : Segment o c l a u, L.data 1 = e := by
  have hc := clock h.zero j hb hh
  have ha : ContinuousOn (sky o c b a ∘ s) (Ici 0) := by
    intro t ht
    exact (((continuous_sky (h.zero.le.trans (j.arrives t ht)) c b a).comp
      (f := fun r => (a,s r)) (x := t)
      (continuousAt_const.prodMk_nhds (j.derivative t ht).continuousAt))).continuousWithinAt
  obtain ⟨p,hp,hf⟩ := hc.compactify ha he
  have hz (ha : a = 0) (v : unitInterval) : p v 0 = 0 := by
    subst a
    let Z : Trajectory ℝ := ⟨fun r => p r 0,by fun_prop⟩
    have hk : Z = 0 := by
      apply hc.dense
      intro t ht
      change Volterra.extend p (fraction o b s t) 0 = 0
      rw [hf t ht]
      change (0:ℝ)^2 * o.R (s t) = 0
      simp
    exact congrArg (fun f : Trajectory ℝ => f v) hk
  refine ⟨⟨p,hz,?_⟩,hp⟩
  intro X hx hx' hr
  have ht : Tendsto (atDial o l X ∘ s) atTop (𝓝 (X u)) := by
    rw [← Volterra.extend_eq]
    exact ((continuous_extend X).tendsto _).comp hu
  obtain ⟨Y,hy,ey,_⟩ := (follow h hx hx' j hb).finish hc field_smooth.continuousOn
    (p := p) (fun t ht => hf t ht) ht hr
  exact ⟨Y,hy,ey⟩

theorem full_segment (h : Travel o l) (g : FinalGauge o c) (a : ℝ) :
    ∃ L : Segment o c l a 1, L.data 1 = last g l :=
  segment h Travel.identity h.positive h.limit (sky_limit a l g) (dial_clock h).limit

theorem early_segment (h : Travel o l) (c a : ℝ) (ht : 0 < t) (hu : dial o l t = u) :
    ∃ L : Segment o c l a u, ∀ z ∈ alive a, (L.data 1,z) ∈ regular := by
  obtain ⟨j,hs⟩ := finite_schedule ht
  have hb : 0 < horizon o t := by
    have he := Optical.strict h.zero self_mem_Ici (mem_Ici.mpr ht.le) ht
    simpa [show horizon o 0 = 0 by simp [horizon,primitive]] using he
  have hh := (dhorizon h.zero ht.le).continuousAt.tendsto.comp hs
  have hv := h.zero.le.trans ht.le
  have ha : ContinuousAt (sky o c (horizon o t) a) t :=
    (continuous_sky hv c (horizon o t) a).comp
      (x := t) (f := fun r => (a,r)) (by fun_prop)
  have hf := ((dial_clock h).speed _ ht.le).continuousAt.tendsto.comp hs
  rw [hu] at hf
  obtain ⟨L,he⟩ := segment h j hb hh (ha.tendsto.comp hs) hf
  exact ⟨L,fun z hz => by rw [he]; exact bright hv _ _ hz⟩

end
end Tidal.Photon
