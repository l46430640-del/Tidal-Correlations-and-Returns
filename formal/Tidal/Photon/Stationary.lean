import Tidal.Photon.Recover
import Tidal.Still.Unique

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable (h : Travel o l)
include h

theorem rest_injective (he : land g z = land g w) (hμ : (land g z).1.1 = 0)
    (hr : mechanical g (land g z) = 0) : z = w := by
  have hh : transfer o (polar o c) z.1 = transfer o (polar o c) w.1 :=
    (reverse_adjust (correction g)).injective (congrArg Prod.fst he)
  have hm : z.1.1 = w.1.1 := (congrArg Prod.fst hh : (transfer o (polar o c) z.1).1 = (transfer o (polar o c) w.1).1)
  have hf : endpoint o (label (polar o c) z.1.1) z.1.2 =
      endpoint o (label (polar o c) w.1.1) w.1.2 := congrArg Prod.snd hh
  rw [← hm] at hf
  change z.1.1 = 0 at hμ
  rw [momentum_land] at hr
  let b := label (polar o c) z.1.1
  have hv : Tendsto (path o b w.1.2) atTop (𝓝 (endpoint o b z.1.2)) := by
    unfold b
    rw [hf]
    exact h.arrives _ _
  have hp := Still.unique (flies h.zero b z.1.2) (flies h.zero b w.1.2)
    (h.arrives _ _) hv (by simp [b,label,hμ]) (by simp [b,label,hμ]) hr
  have hq : z.1 = w.1 := Prod.ext hm (by simpa using hp)
  have ht : Shape (land g) := by
    intro y
    rw [(h.shape g).shape y]
    exact ⟨rfl,rfl⟩
  exact ht.lift (congrArg Prod.snd he) hq

theorem axial_injection (ha : a ≠ 0) (he : evolve h c 1 a z = evolve h c 1 a w)
    (hμ : (evolve h c 1 a z).1.1 = 0) (hr : mechanical g (evolve h c 1 a z) = 0) :
    z = w := by
  have hp := abs_ne_zero.mpr ha
  obtain ⟨x,rfl⟩ := (homothety hp).surjective z
  obtain ⟨y,rfl⟩ := (homothety hp).surjective w
  change evolve h c 1 a (scale |a| x) = evolve h c 1 a (scale |a| y) at he
  change (evolve h c 1 a (scale |a| x)).1.1 = 0 at hμ
  change mechanical g (evolve h c 1 a (scale |a| x)) = 0 at hr
  rw [positive_end h ha g] at he hμ hr
  rw [positive_end h ha g] at he
  rw [momentum_scale] at hr
  change |a| • (land g x).1.1 = 0 at hμ
  have hi : land g x = land g y := (homothety hp).injective he
  exact congrArg (homothety hp) (rest_injective h hi
    ((smul_eq_zero.mp hμ).resolve_left hp) ((mul_eq_zero.mp hr).resolve_left hp))

end
end Tidal.Photon
