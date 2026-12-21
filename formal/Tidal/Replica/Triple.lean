import Tidal.Replica.Exponents
import Tidal.Replica.Encounter

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}
open Passage Shadow Panorama
variable {z : Train} {i : ℕ} {γ : ℝ → ℝ} {δ : ℝ}

open Zoom (Side)

def place (r : Reference) (z : Train) (γ : ℝ → ℝ) (i : ℕ) (σ : Side) : Weaver.Point :=
  let t := endpoint z i σ
  r.site t (γ (r.clock t))

def Signals (s : Model) (r : Reference) (z : Train) (γ : ℝ → ℝ) (i : ℕ)
    (δ q C D L b : ℝ) : Prop :=
  |measure s r z γ i - Passage.integral (parameter b)| ≤ error z i δ+60*err z i ∧
  ∀ σ : Side, let p := place r z γ i σ
    Prism.Matched (s.pi p) (Prism.powers σ (parameter b)) (3*(L*tolerance z i δ)) ∧
    (σ = .incoming ∨ q ≤ parameter b → Prism.Readings (s.index p)
      (Optics.balance (s.physical p)) b (C*tolerance z i δ) (D*tolerance z i δ^2) σ)

namespace Path
variable (h : Path s r z γ δ)
include h

theorem predicted {q : ℝ} (hq : 1 < q) :
    ∃ C D L : ℝ, 1 ≤ C ∧ 0 < D ∧ 1 ≤ L ∧ ∀ᶠ i in atTop,
      ∀ b, Estimate z i b → Signals s r z γ i δ q C D L b := by
  have hp := sub_pos.mpr hq
  let d := min 1 ((q-1)^2/(1+q^2))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨C,D,L,hC,hD,hL,he⟩ := ends z h.radial s h.margin hd
  refine ⟨C,D,L,hC,hD,hL,?_⟩
  filter_upwards [bands z,h.impulse,interval z h.copies,interval z h.away,he]
    with i hi hv hc ha hs b hb
  refine ⟨hv _ hb,fun σ => ?_⟩
  have ht : endpoint z i σ ∈ Icc (incoming z i) (outgoing z i) := by
    cases σ
    · exact left_mem_Icc.mpr hi.ordered.le
    exact right_mem_Icc.mpr hi.ordered.le
  obtain ⟨hm,hu⟩ := hs _ _ (ha _ ht) hb σ (hc _ ht)
  refine ⟨hm,fun hσ => hu ?_⟩
  cases σ
  · exact (min_le_left ..).trans (entrance hb.large)
  exact (min_le_right ..).trans (departure hb.large hq (hσ.resolve_left (by simp)))

theorem from_event {q : ℝ} (hq : 1 < q) :
    ∃ C D L : ℝ, 1 ≤ C ∧ 0 < D ∧ 1 ≤ L ∧ ∀ᶠ i in atTop,
      ∃ t ∈ Ioo (incoming z i) (outgoing z i),
        (∀ u ∈ Icc (incoming z i) (outgoing z i),
          s.pi (r.site u (γ (r.clock u))) 0 0 = 0 ↔ u = t) ∧
        ∀ b, Reading s (r.site t (γ (r.clock t))) b → Signals s r z γ i δ q C D L b := by
  obtain ⟨C,D,L,hC,hD,hL,he⟩ := h.predicted hq
  refine ⟨C,D,L,hC,hD,hL,?_⟩
  filter_upwards [h.instrument,he] with i hi hs
  obtain ⟨t,hp,hu,_,hr⟩ := hi
  exact ⟨t,hp.location,hu,fun b hb => hs b (hr b hb)⟩

theorem electric :
    Tendsto (fun i => Optics.balance (s.physical (place r z γ i .incoming))) atTop (𝓝 0) := by
  obtain ⟨C,D,L,_,_,_,he⟩ := h.predicted (show (1:ℝ)<2 by norm_num)
  have ht := ((tends z δ).pow 2).const_mul D
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  have hb := he.mono fun i hi => ((hi _ (crossing z i)).2 .incoming).2 (Or.inl rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ hi => hi.2.1) (hb.mono fun _ hi => hi.2.2)

end Path

theorem Normal.path (h : Normal s r x) (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    Path s r z (fun _ => x) |sin (r.angle x)| := by
  refine ⟨hr,abs_pos.mpr ha,h,.of_forall fun _ => le_rfl,?_⟩
  exact .of_forall fun T => ⟨0,hasDerivAt_const _ _,by rw [abs_zero]; exact (AreaWave.a_pos _ _).le⟩

theorem Normal.electric (h : Normal s r x) (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    Tendsto (fun i => Optics.balance (s.physical (r.site (incoming z i) x))) atTop (𝓝 0) :=
  (h.path hr ha).electric

end
end Tidal.Replica
