import Tidal.Science.Axes
import Tidal.Motion.Clock
import Tidal.Motion.Compare

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Motion
variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric}

/-- Any free fall towards zero area from the specified launch, in its own
parameter and with an arbitrary origin for proper time. -/
structure Flight (g : Weaver.Metric) (b : Logbook A C x) where
  T : ℝ → ℝ
  ξ : ℝ → ℝ
  η : ℝ → ℝ
  θ : ℝ → ℝ
  τ : ℝ → ℝ
  v : ℝ → Particle.Velocity
  fall : Vacuum.Fall g T ξ η θ τ v
  area : T 0 = A
  angle : θ 0 = b.θ 0
  boost : v 0 = b.start

namespace Flight
variable (f : Flight g b)

def clock := atTime b.a.o.T ∘ f.T
def point (t : ℝ) := (f.T t,f.θ t)
def elapsed (t : ℝ) := f.τ t - f.τ 0

structure Same (f : Flight g b) (ξ η : ℝ → ℝ) : Prop where
  change : Clock f.clock
  through : Tendsto f.T atTop atTop → BijOn f.clock (Ici 0) (Ici 0) ∧ Tendsto f.clock atTop atTop
  agrees : ∀ t ≥ 0,
    f.point t = b.point (f.clock t) ∧
    f.ξ t = ξ (f.clock t) ∧ f.η t = η (f.clock t) ∧
    f.elapsed t = Particle.proper b.a.o b.θ b.v (f.clock t) ∧
    f.v t = b.v (f.clock t) ∧
    Vacuum.reading g (Weaver.radius (f.point t)) (f.v t) = b.tide (f.clock t)

end Flight

theorem Actual.unique (p : Actual g b) (s : Weaver.Cylinder g) (X Y : ℝ) :
    ∃ ξ η : ℝ → ℝ, ξ 0 = X ∧ η 0 = Y ∧
      Vacuum.Fall g b.a.o.T ξ η b.θ (Particle.proper b.a.o b.θ b.v) b.v ∧
      ∀ f : Flight g b, f.ξ 0 = X → f.η 0 = Y → f.Same ξ η := by
  obtain ⟨ξ,η,hx,hy,h⟩ := p.path X Y
  refine ⟨_,_,hx,hy,h,fun f hX hY => ?_⟩
  have he : f.T 0 = b.a.o.T 0 := f.area.trans (congrArg Prod.fst b.starts).symm
  have hf := Motion.along s f.fall
  have hb := Motion.along s h
  obtain ⟨hc,hu⟩ := hf.clock hb b.a.o.T_atTop he
  refine ⟨hc,fun ht => ⟨translate hf hb b.a.o.T_atTop ht he,hc.cofinal hb.strict hu ht⟩,?_⟩
  intro t ht
  have hv := hc.nonneg ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Motion.unique s f.fall h he (hX.trans hx.symm) (hY.trans hy.symm)
    f.angle f.boost ht hv (hu t ht).symm
  have hq : f.point t = b.point (f.clock t) := Prod.ext (hu t ht).symm h₃
  have hz : Particle.proper b.a.o b.θ b.v 0 = 0 := by simp [Particle.proper,Frame.primitive]
  rw [hz,sub_zero] at h₄
  refine ⟨hq,h₁,h₂,h₄,h₅,?_⟩
  rw [hq,h₅]
  exact p.measurement _ hv

/-- Any continuous choice of measuring axes along a complete record
can be used directly with the observer theorems. -/
theorem Flight.Same.axes {f : Flight g b} {ξ η : ℝ → ℝ}
    (h : f.Same ξ η) (ht : Tendsto f.T atTop atTop)
    (e : ℝ → Frame.Axis → Boost.Four) (ho : ∀ t ≥ 0, Gauge.Ortho (e t))
    (hv : ∀ t ≥ 0, e t Frame.Axis.O = (f.v t).atAxis)
    (he : ∀ t > 0, ContinuousAt e t) :
    ∃ a : Axes b, ∀ t ≥ 0,
      Gauge.measured g (Weaver.radius (f.point t)) (e t) = a.matrix g (f.clock t) := by
  obtain ⟨hb,_⟩ := h.through ht
  let c := Motion.atTime f.clock
  have hi (t : ℝ) (ht : 0 ≤ t) : 0 ≤ c t ∧ f.clock (c t) = t :=
    Function.invFunOn_pos (hb.surjOn ht)
  have hl (t : ℝ) (ht : 0 ≤ t) : c (f.clock t) = t := hb.injOn.leftInvOn_invFunOn ht
  have hp (t : ℝ) (ht : 0 < t) : 0 < c t := by
    apply (h.change.strict.lt_iff_lt (mem_Ici.mpr le_rfl) (hi _ ht.le).1).mp
    rw [h.change.zero,(hi _ ht.le).2]
    exact ht
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt c t :=
    (inverse_cont (s := Ici 0) h.change.strict hi _ ht.le).continuousAt (Ici_mem_nhds ht)
  have htime (t : ℝ) (ht : 0 ≤ t) : e (c t) Frame.Axis.O = (b.v t).atAxis := by
    obtain ⟨_,_,_,_,hv',_⟩ := h.agrees _ (hi _ ht).1
    rw [hv _ (hi _ ht).1,hv',(hi _ ht).2]
  refine ⟨⟨e ∘ c,fun _ ht => ho _ (hi _ ht).1,htime,
    fun t ht => (he _ (hp _ ht)).comp (hc _ ht)⟩,fun t ht => ?_⟩
  change _ = Gauge.measured g _ (e (c (f.clock t)))
  rw [hl t ht,(h.agrees t ht).1]

end
end Tidal.Letter
