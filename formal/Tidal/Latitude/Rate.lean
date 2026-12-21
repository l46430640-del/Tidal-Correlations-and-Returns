import Tidal.Latitude.Polar
import Tidal.Latitude.Secant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

open Sharp
variable {ι : Type} {s : Scale ι} {A : ι → Train} {J : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}

theorem signal_eq (hs : z ∈ Ioo (0:ℝ) 1) : Ranks.Kasner (recover z) = z := by
  obtain ⟨hc,he⟩ := decoded (Ioo_subset_Icc_self hs)
  have hp := hc.1.lt_of_ne (by
    intro h
    rw [← h, Ranks.Kasner] at he
    norm_num at he
    exact hs.1.ne he)
  exact (symmetry hp).trans he

theorem polar_fast (e : Epoch s A J C) (p : Anchor s A J m)
    (hw : ∀ᶠ i in s.u, Window (A i) (J i) (T i) C)
    (hp : ∀ᶠ i in s.u, sense (A i) (J i) (T i) (Θ i)) :
    Fast s (Sharp.rate s A J T) (fun i =>
      reading (A i) (T i) (Θ i) - q (A i).r (J i)) := by
  obtain ⟨hf,hs⟩ := read_window e p hw hp
  obtain ⟨_,_,_,_,_,M⟩ := central_window e p hw Θ
  have hM := (model_accuracy e p hw M).re
  have hb := Sharp.reciprocal e p T
  refine Fast.congr (Fast.add (Fast.neg (cancel p.read_q hf p.sweep.ordered ?_)) hb) ?_
  · apply hM.congr
    filter_upwards [e.control,hp,hs] with i hi hh hl
    have h := axis_reading (Finite.valid hi (J i)) (axis_phase hh)
    change (S (pose (A i).o (T i) (Θ i))-modelValue (origin (A i) (J i))
      (pose (A i).o (T i) (Θ i))).re = _
    rw [Complex.sub_re,h,Complex.ofReal_re,reading,signal_eq hl]
    rfl
  exact .of_forall fun _ => by ring

end
end Tidal.Latitude
