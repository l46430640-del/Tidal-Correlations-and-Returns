import Tidal.Photon.Impulse
import Tidal.Photon.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {X Y : Film}

theorem at_live (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a)
    (t : ℝ) : atDial o l X t ∈ alive a :=
  invariant h hx 0 _ hz

theorem cont_sky (h : Travel o l) (c a : ℝ) : ContinuousOn (sky o c l a) (Ici 0) :=
  fun t ht => ((continuous_sky (h.zero.le.trans ht) c l a).comp
    (show ContinuousAt (fun r : ℝ => (a,r)) t by fun_prop)).continuousWithinAt

theorem speed_continuous (h : Travel o l) (ht : 0 ≤ t) : ContinuousAt (tick o l) t :=
  continuousAt_const.mul ((o.flow t (h.zero.le.trans ht)).hR.continuousAt.div_const l)

def law (o : Orbit) (c l : ℝ) (q : Movie × ℝ) :=
  tick o l q.2 • field (sky o c l q.1.1 q.2,atDial o l q.1.2 q.2)

theorem rate (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a) (ht : 0 ≤ t) :
    HasDerivWithinAt (atDial o l X)
      (tick o l t • field (sky o c l a t,atDial o l X t)) (Ici 0) t := by
  apply rate_limit (x := fun p : Movie => atDial o l p.2) (v := law o c l) ht hx
  · intro s hs
    exact (view_continuous h hs X).comp (f := fun p : Movie => (p.2,s)) (x := (a,X))
      (show ContinuousAt (fun p : Movie => (p.2,s)) (a,X) by fun_prop)
  · have hu := h.zero.le.trans ht
    have hr := bright hu c l (at_live h hx hz t)
    have hf := field_smooth.continuousOn.continuousAt (regular_open.mem_nhds hr)
    exact ((speed_continuous h ht).comp (f := Prod.snd) (x := ((a,X),t)) continuousAt_snd).smul
      (hf.comp (x := ((a,X),t)) (f := fun p : Movie × ℝ =>
          (sky o c l p.1.1 p.2,atDial o l p.1.2 p.2)) (((continuous_sky hu c l a).comp (f := fun p : Movie × ℝ => (p.1.1,p.2)) (x := ((a,X),t))
        (show ContinuousAt (fun p : Movie × ℝ => (p.1.1,p.2)) ((a,X),t) by fun_prop)).prodMk_nhds
          ((view_continuous h ht X).comp (f := fun p : Movie × ℝ => (p.1.2,p.2)) (x := ((a,X),t))
          (show ContinuousAt (fun p : Movie × ℝ => (p.1.2,p.2)) ((a,X),t) by fun_prop))))
  rintro ⟨b,Y⟩ ⟨hb,z,he⟩ s hs
  change HasDerivWithinAt (atDial o l Y)
    (tick o l s • field (sky o c l b s,atDial o l Y s)) (Ici 0) s
  rw [he _ hs]
  exact (massive h.zero hs hb c z (tick_mul h s)).hasDerivWithinAt.congr he (he _ hs)

theorem runs (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a) :
    Runs (sky o c l a) (tick o l) regular field (X 0) (atDial o l X) := by
  refine ⟨begin_at h X,fun t ht => (rate h hx hz ht).continuousWithinAt,
    fun t ht => bright (h.zero.le.trans ht) _ _ (at_live h hx hz t),?_⟩
  exact fun t ht => (rate h hx hz ht).mono (Ici_subset_Ici.mpr ht)

theorem unique (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
    (hz : X 0 ∈ alive a) (he : X 0 = Y 0) : X = Y := by
  have hr := runs h hy (he ▸ hz)
  rw [← he] at hr
  exact (dial_clock h).dense fun t ht => (runs h hx hz).unique hr (cont_sky h _ _)
    (dial_clock h).continuous regular_open field_smooth (show t ∈ Ici (0:ℝ) from ht)

end
end Tidal.Photon
