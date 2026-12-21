import Tidal.Records.Devices
import Tidal.Records.Exposure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

variable {L H : ℝ → ℝ} {m : Device}

def Bands (s : Model) (γ : ℝ → ℝ) (J : Set ℝ) (Z L H : ℝ → ℝ) :=
  ∀ᶠ t in atTop, t ∈ J → Z t ∈ Icc (5/2:ℝ) 3 →
    (observed s γ (L t)).re ∈ Ioo (44/100:ℝ) (56/100) ∧
    (observed s γ (H t)).re ∈ Ioo (70/100:ℝ) (89/100) ∧
    13/100 < intensity s γ (L t) ∧ 1/5 < intensity s γ (H t)

structure Profile (s : Model) (γ : ℝ → ℝ) (J : Set ℝ) (Z L H : ℝ → ℝ) : Prop where
  law : Response J Z (fun t => triple s γ (L t) (H t))
  bands : Bands s γ J Z L H

theorem profile (h : Match r A F J Z) (hc : Copies s r γ) (d : Dates A L H)
    (hr : Response A F (fun t => Chronicles.triple r.o (r.line γ) (L t) (H t)))
    (hv : Visible A F r.o (r.line γ) L H) :
    Profile s γ J Z (lift r L) (lift r H) := by
  constructor
  · apply Records.response h hr
    filter_upwards [d.available hc,eventually_ge_atTop r.o.a] with t ht ha he
    rw [lift_clock ha,lift_clock ha]
    exact (window_eq (ht he).1 (ht he).2).symm
  apply forward r
  filter_upwards [d.available hc,hv,h.hits,h.same,eventually_ge_atTop r.o.a]
    with t ht hi hh hf ha hj hz
  have he := hh.mpr hj
  obtain ⟨hle,hs⟩ := ht he
  have hu := hs _ (left_mem_Icc.mpr hle)
  have hw := hs _ (right_mem_Icc.mpr hle)
  rw [lift_clock ha,lift_clock ha,strength hu,strength hw,observed,observed]
  rw [← hf] at hz
  have h₁ := hu.index
  have h₂ := hw.index
  rw [Reference.site] at h₁ h₂
  rw [h₁,h₂]
  exact hi he hz

/-- All observers can use the same pair of physical windows selected by any one record. -/
theorem common (hs : Survey r.o C) (hp : Transits.Path r.o (r.line γ) δ) (h : Reads s r γ m) :
    ∃ L H : ℝ → ℝ, Dates (events s γ m) L H ∧ ∀ ψ ε, Copies s r ψ →
      Transits.Path r.o (r.line ψ) ε → Profile s ψ (events s γ m) (value s γ m) L H := by
  obtain ⟨L,H,h₁,h₂,h₃⟩ := Chronicles.histogram hs hp (.of_forall Chronicles.rests) m
  have d : Dates (m.events r.o (r.line γ)) L H := ⟨h₁,h₂⟩
  refine ⟨_,_,d.lifted h,fun ψ ε hc hj => ?_⟩
  exact profile h hc d (h₃ _ _ hj).1 (h₃ _ _ hj).2

end
end Tidal.Records
