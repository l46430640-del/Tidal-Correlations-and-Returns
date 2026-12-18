import Tidal.Science.Readers
import Tidal.Symmetry.Rescale

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Metric observations with the full curvature contraction in an
arbitrary carried tetrad. All limits below use actual proper time. -/

open Symmetry Weaver
variable {A C x z r K : ℝ} {v : Particle.Velocity} {b : Logbook A C x} {g : Weaver.Metric}

namespace Logbook
variable (b)

theorem last_time : Tendsto b.parameter (𝓝[<] b.endTime) atTop := by
  refine tendsto_atTop.2 fun t => ?_
  have ht := b.alive (le_max_left 0 t)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
  have hm : a ∈ b.life := ⟨ht.1.trans ha.1.le,ha.2⟩
  have hi := b.geodesic.strict.lt_iff_lt (le_max_left 0 t) (b.time hm).1
  exact (le_max_right 0 t).trans (hi.mp (ha.1.trans_eq (b.time hm).2.symm)).le

def site (r : ℝ) := radius (b.point (b.parameter r))

theorem collapse (g : Weaver.Metric) :
    Tendsto (fun r => size g (b.site r)) (𝓝[<] b.endTime) (𝓝 0) := by
  simp only [site,size_eq _ _ (radius_pos _)]
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (b.a.o.T_atTop.comp b.last_time))

theorem diverges : Tendsto (fun r => Cutoff.K b.a.o b.θ (b.parameter r))
    (𝓝[<] b.endTime) atTop := by
  change Tendsto (Cutoff.K b.a.o b.θ ∘ b.parameter) _ _
  refine Tendsto.comp ?_ b.last_time
  refine (tendsto_exp_atTop.comp b.track.high).congr' ?_
  filter_upwards [eventually_ge_atTop b.a.o.a] with t ht using exp_log (b.track.sample ht).1

end Logbook

def Axes.contraction (f : Axes b) (g : Weaver.Metric) (K r : ℝ) :=
  Symmetry.matrix g K (b.site r) (f.e (b.parameter r))

theorem Axes.physical (f : Axes b) (s : Cylinder g) (r : ℝ) :
    f.contraction g 1 r = f.weyl g r := matrix_eq s (radius_pos _) _

theorem Axes.dials (f : Axes b) (s : Cylinder g) (hk : 0 < K) (r : ℝ) :
    let m := f.contraction (withTwist g K) K r
    Tides.special m = f.signal g r ∧ Optics.balance m = Optics.balance (f.weyl g r) ∧
    Instant.prediction m = Instant.prediction (f.weyl g r)/K := by
  simp only [contraction,Logbook.site,matrix_scale s (radius_pos _) hk]
  exact Symmetry.dials hk (f.weyl g r)

namespace Observed
variable (h : Observed g b z v)
include h

theorem scale (f : Axes b) (hk : 0 < K) (hr : r ∈ b.life) :
    Spectral.IsScale (f.contraction (withTwist g K) K r)
      (K*Cutoff.K b.a.o b.θ (b.parameter r)) := by
  rw [Axes.contraction,Logbook.site,matrix_scale h.geometry (radius_pos _) hk]
  exact Symmetry.cutoff hk (h.toActual.axes f (b.time hr).1).2.1

theorem singular (f : Axes b) (M : ℝ) :
    ∀ᶠ r in 𝓝[<] b.endTime, ∃ w, Spectral.Eigen (f.contraction g 1 r) w ∧ M < ‖w‖ := by
  filter_upwards [Ioo_mem_nhdsLT b.end_pos,b.diverges.eventually (eventually_gt_atTop (max M 1))]
    with r hr hm
  have hu : r ∈ b.life := Ioo_subset_Ico_self hr
  have hs := (h.toActual.axes f (b.time hu).1).2.1
  obtain ⟨w,hw,he⟩ := hs.attains
  rw [f.physical h.geometry]
  refine ⟨w,hw,?_⟩
  rw [he]
  exact ((le_max_left _ _).trans_lt hm).trans_le (le_self_pow₀
    ((le_max_right _ _).trans hm.le) (by decide))

theorem trajectory (hk : 0 < K) (X Y : ℝ) :
    ∃ ξ η : ℝ → ℝ, ξ 0 = X ∧ η 0 = Y ∧
      ∀ t ≥ 0, travel (withTwist g K) K b.a.o.T ξ η b.θ (fun s => b.age s/K) b.v t := by
  obtain ⟨ξ,η,hx,hy,hf⟩ := h.path (X*K) (Y*K)
  exact ⟨fun t => ξ t/K,fun t => η t/K,by simp only [hx,mul_div_cancel_right₀ _ hk.ne'],
    by simp only [hy,mul_div_cancel_right₀ _ hk.ne'],fun _ ht => proper_scale hk (hf _ ht)⟩

theorem generator {u : Flux.Base} {c l d ε : ℝ} (hg : Vacuum.Initial g u c l d ε) (ha : A = u 0) :
    0 < deriv b.age 0 ∧
    deriv (fun t => length g (radius (b.point t))) 0 / deriv b.age 0 =
      v.G * (Data.P u z/(2*Data.ell u)) := by
  obtain ⟨_,_,_,_,hf⟩ := h.path 0 0
  let w : Vacuum.World u c l d ε := ⟨g,h.geometry,hg⟩
  have ht : b.a.o.T 0 = u 0 := by
    have hx := b.initial.trans ha
    rwa [Train.T,b.track.launch,b.geodesic.zero] at hx
  rw [← h.position,← h.initial]
  exact Symmetry.along w (hf 0 le_rfl) ht

end Observed

end
end Tidal.Letter
