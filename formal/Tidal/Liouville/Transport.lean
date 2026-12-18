import Tidal.Liouville.Proper

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! A uniform limit on the whole lifted plane. There is no need
to differentiate the limiting map at zero terminal momentum. -/

variable {a : Mark} {x : State} {f : Plane → Plane}

def Uniform (a : Mark) (x : State) (f : Plane → Plane) := TendstoUniformly (sheet a x) f atTop

namespace Uniform
variable (h : Uniform a x f)
include h

theorem proper : IsProperMap f := by
  have hc := TendstoUniformly.continuous h ((eventually_ge_atTop (0:ℝ)).mono
    (fun _ ht => continuous a x ht)).frequently
  apply BoundedDrift.proper _ hc
  obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Metric.tendstoUniformly_iff.mp h 1 one_pos)).exists
  obtain ⟨B,hB⟩ := finite_drift a x ht
  refine ⟨1+B,fun p => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle _ (sheet a x t p) _).trans
    (add_le_add (hh p).le (by rw [dist_eq_norm]; exact hB p))

theorem onto : Function.Surjective f := by
  intro y
  by_contra hh
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp h.proper.isClosed_range.isOpen_compl
    y (show y ∈ (range f)ᶜ from hh)
  obtain ⟨t,ht,ha⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Metric.tendstoUniformly_iff.mp h ε hε)).exists
  obtain ⟨p,rfl⟩ := (bijective a x ht).2 y
  exact he (Metric.mem_ball.mpr (ha p)) (mem_range_self p)

theorem covers {K U : Set Plane} (hk : IsCompact K) (ho : IsOpen U) (hu : f ⁻¹' K ⊆ U) :
    ∀ᶠ t in atTop, K ⊆ sheet a x t '' U := by
  have hs : K ⊆ (f '' Uᶜ)ᶜ := by
    rintro _ hy ⟨p,hp,rfl⟩
    exact hp (hu hy)
  obtain ⟨ε,hε,hb⟩ := hk.exists_thickening_subset_open
    (h.proper.isClosedMap _ ho.isClosed_compl).isOpen_compl hs
  filter_upwards [eventually_ge_atTop (0:ℝ),Metric.tendstoUniformly_iff.mp h ε hε]
    with t ht he y hy
  obtain ⟨p,rfl⟩ := (bijective a x ht).2 y
  refine ⟨p,?_,rfl⟩
  by_contra hn
  exact hb (Metric.mem_thickening_iff.mpr ⟨_,hy,he p⟩) ⟨p,hn,rfl⟩

theorem preserves_area : MeasurePreserving f volume volume := by
  have hm := h.proper.continuous.measurable
  refine ⟨hm,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS]
  refine le_antisymm (limit_le a x (TendstoUniformly.tendsto_at h) S) ?_
  rw [hS.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K => iSup_le fun hs => iSup_le fun hk => ?_
  by_contra! hh
  obtain ⟨U,hu,ho,he⟩ := (f ⁻¹' S).exists_isOpen_lt_of_lt _ hh
  obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (h.covers hk ho ((preimage_mono hs).trans hu))).exists
  exact he.not_ge ((measure_mono hb).trans (preserves a x ht ho.measurableSet).le)

theorem inverse (hi : Function.Injective f) :
    ∃ e : Plane ≃ₜ Plane, (e : Plane → Plane) = f ∧ MeasurePreserving e volume volume := by
  let e := Equiv.ofBijective f ⟨hi,h.onto⟩
  exact ⟨e.toHomeomorphOfContinuousClosed h.proper.continuous h.proper.isClosedMap,rfl,
    h.preserves_area⟩

end Uniform

end
end Tidal.Liouville
