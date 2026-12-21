import Tidal.MotionPeak.Pair
import Tidal.Transits.Strip
import Tidal.MotionPeak.Tests

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Tides Transits

theorem position (C δ : ℝ) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → ∀ v,
      Summit w.a w.j C w.t w.θ v →
        (origin w.a w.j).y w.pose.h < (origin w.a w.j).mid ∧ Tides.signal w.pose < 0 := by
  apply scan_late
  apply ultra
  intro u hu
  have ht := (forward (start_top C δ)).mono_left hu
  let s := onScale ht
  obtain ⟨_,hr,_⟩ := Read.top s
  have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,.of_forall fun _ => le_rfl,_,hr⟩
  obtain ⟨x,p⟩ := e.base
  refine all_real fun v => Ultrafilter.eventually_imp.mpr fun hp => ?_
  have hw := hp.mono fun _ h => h.toWindow
  obtain ⟨h,z,_,_,f,M⟩ := central_window e p hw Scan.θ
  obtain ⟨_,hv⟩ := of_bound s (hp.mono fun _ hi => hi.speed)
  have h₀ := (mul_eq_zero.mp ((central_signal M hv).eq (Read.zero s)
    (hp.mono fun _ hi => hi.zero))).resolve_left p.sweep.nz
  have hy : x.y h = 0 := by simp [Core.y,h₀]
  have hh := f.inland f.unit hy.ge (hy.trans_lt f.sweep.radius)
  obtain ⟨_,hc,hs⟩ := f.read_signal hh
  have ha := f.split.1.trans f.split.2.1
  exact ((f.read_y f.re).lt f.read_mid (hy.trans_lt ha)).and
    (hs.lt (Read.zero s) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hc (sub_neg.mpr (hy.trans_lt f.split.1)))
      (sub_pos.mpr (hy.trans_lt (ha.trans f.split.2.2.2)))))

theorem before (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ u, Geodesic a.o γ u → (∀ t ∈ arc a i, δ ≤ |sin (γ t)|) →
      ∀ r, Pass a i γ r → peak a γ i < r := by
  obtain ⟨A,hA⟩ := position C δ
  filter_upwards [late ha 96 hd,Transits.verified ha hd,(a.diverges.comp
    (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop A)]
    with i hi he hh γ u hg hs r hr
  have h := fall hi hs hg
  have ht : Through a i γ δ := ⟨he,fun _ hu => ⟨hs _ hu,_,h.slow _ hu,h.track _ hu.1⟩⟩
  have hm := hA ⟨a,i,ha,_,_,inside a γ i,hs _ (inside a γ i)⟩ hh _ h.summit
  exact lt_of_not_ge fun hl => hm.2.not_ge
    ((first_half ht hr (inside a γ i) hl).2 hm.1.le)

end
end Tidal.MotionPeak
