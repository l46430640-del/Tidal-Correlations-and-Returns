import Tidal.Realize.Prescription

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}

theorem poly_real (d : Vector m) (j : Field) :
    RealOn {p | Disk.IsReal p} (poly d j) :=
  taylor_real (c := fun i => varied (embed d) (pick m j i))
    fun _ _ => varied_real (embed_real d) _

theorem coeff_real (d : Vector m) (k : ℕ) :
    RealOn {p | Disk.IsReal p} (coeff d k) := by
  intro z hz hp
  simp [coeff,poly_real d .w z hz hp,poly_real d .n z hz hp]

theorem completed_real (d : Vector m) (k : ℕ) :
    RealOn {p | Disk.IsReal p} (completed d k) :=
  prescribe_real (poly_real d .M) (poly_real d .F) (fun _ _ => coeff_real d _) _

namespace Input
variable (h : Input s A d δ G)
include h

theorem bound : Bounds.Bounded s (fun i => embed (d i)) := by
  apply Bounds.Bounded.vector
  intro j
  obtain ⟨k,hk⟩ := h.numbers
  exact ⟨k,hk.mono fun i hi => by
    simp only [embed,Complex.norm_real]
    exact (norm_le_pi_norm (d i) j).trans hi⟩

theorem analytic (j : Field) : Datum s (realSlice m) (fun i => poly (d i) j) :=
  ⟨(polynomial_family h.bound m (pick m j)).1,
    .of_forall fun _ hz => poly_real _ _ _ hz.1 hz.2⟩

theorem jets (j : Field) : ∀ᶠ z in (s.space (Params m)).l, ∀ k < m,
    (D (axis (Params m)))^[k] (poly (d z.1) j) (0,z.2) =
      embed (d z.1) (pick m j k) + z.2 (pick m j k) :=
  (polynomial_family h.bound m (pick m j)).2.1

theorem center (j : Field) : ∀ᶠ i in s.l, poly (d i) j 0 = (d i (pick m j 0) : ℂ) := by
  filter_upwards [Scale.zero_mem (h.jets j)] with i hi
  exact (hi 0 h.positive).trans (add_zero _)

theorem npos : ∀ᶠ i in s.l, 0 < ((family d).n i 0).re := by
  filter_upwards [h.center .n,h.gap] with i hi hg
  simp only [family,hi,Complex.ofReal_re]
  exact hg.2.2.2.2.2

theorem na : Away s (fun i => (family d).n i 0) := by
  obtain ⟨k,hk⟩ := h.density
  refine ⟨k,?_⟩
  filter_upwards [hk,h.center .n] with i hi he
  simp only [family,he,Complex.norm_real]
  exact hi

theorem timing : Track.Timing s A (family d).g (family d).f0 m δ G := by
  refine ⟨h.late,h.size,h.margin,?_⟩
  filter_upwards [h.gap,h.center .w,h.center .f] with i h₁ h₂ h₃
  simp only [Track.Data.g,Track.Data.f0,family,h₂,h₃,Complex.ofReal_re]
  exact ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1⟩

theorem coeff_units (hk : k < m) : Away s (fun i => coeff (d i) k 0) := by
  have he : Away s (fun i => poly (d i) .w 0 - k) := by
    apply (Away.const s (d := (1:ℂ)) one_ne_zero).mono
    filter_upwards [h.timing.rate hk] with i hi
    rw [norm_one]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.natCast_re]
    exact (by norm_num : (1:ℝ) ≤ 3).trans hi.1
  exact ((Away.const s (d := (2:ℂ)) (by norm_num)).mul h.na).mul he

theorem chain :
    Chain s m (fun i => coeff (d i)) (fun i => forwardSlope (d i)) := by
  apply Chain.of_forward (h.analytic .M).tame (h.analytic .F).tame _ _ h.active
  · intro k _
    exact (((Tame.const s (2:ℂ)).mul (h.analytic .n).tame).mul
      ((h.analytic .w).tame.sub (Tame.const s (k:ℂ))))
  · exact fun _ hk => h.coeff_units hk

theorem start :
    Track.Start s (realSlice m) (axis (Params m)) (family d) A m δ G := by
  refine ⟨h.timing,h.even,h.analytic .w,h.analytic .f,h.analytic .n,?_,
    h.npos,h.na,?_,?_,fun _ hk => h.chain.active_center hk,
    fun _ hk i => rule (d i) hk,fun i x => congrFun (stop (d i)) x⟩
  · exact ⟨varied_bound h.bound none,.of_forall fun _ hz =>
      varied_real (embed_real _) _ _ hz.1 hz.2⟩
  · filter_upwards [h.gap] with i hi
    simp only [family,varied,embed,Prod.snd_zero,Pi.zero_apply,add_zero,Complex.ofReal_re]
    exact hi.2.2.2.2.1
  · intro k _
    exact ⟨h.chain.finish_bound k,.of_forall fun _ hz => completed_real _ _ _ hz.1 hz.2⟩

end Input

end
end Tidal.Realize
