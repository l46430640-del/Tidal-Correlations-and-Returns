import Tidal.FreeFall.Targets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

variable {F : ℕ → Plane → Plane}

def Ends (F : ℕ → Plane → Plane) (S : Set ℝ) (B : ℝ) :=
  {p | (∃ x ∈ S, Tendsto (fun n => F n p 0) atTop (𝓝 x)) ∧
    ∀ᶠ n in atTop, |F n p 1| ≤ B}

theorem event_limit {D : Set Plane} {V : ℕ → Set Plane} {m : ℝ≥0∞}
    (hv : ∀ n, volume (V n) ≤ m) (hd : ∀ p ∈ D, ∀ᶠ n in atTop, p ∈ V n) :
    volume D ≤ m := by
  let U (n : ℕ) := {p | ∀ j ≥ n, p ∈ V j}
  have hm : Monotone U := fun _ _ hab _ hw j hj => hw j (hab.trans hj)
  have hs : D ⊆ ⋃ n, U n :=
    fun p hp => mem_iUnion.mpr (eventually_atTop.mp (hd p hp))
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show U n ⊆ V n from fun _ hw => hw n le_rfl)).trans (hv n)

theorem outer {D : Set Plane} (hb : 0 < B)
    (h : ∀ U, S ⊆ U → IsOpen U → volume D ≤ volume U * ENNReal.ofReal (2*B)) :
    volume D ≤ volume S * ENNReal.ofReal (2*B) := by
  by_contra! hh
  have hp := ENNReal.ofReal_pos.mpr (show 0 < 2*B by positivity)
  have hd := (ENNReal.lt_div_iff_mul_lt (Or.inl hp.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hh
  obtain ⟨U,hu,ho,he⟩ := S.exists_isOpen_lt_of_lt _ hd
  exact (ENNReal.mul_lt_of_lt_div he).not_ge (h U hu ho)

/-- A bound on the final strip suffices. Only the position needs to converge,
and only on the part being measured. -/
theorem bound (hf : ∀ n, ∀ U, volume (F n ⁻¹' U) ≤ volume U) (S : Set ℝ) (hb : 0 < B) :
    volume (Ends F S B) ≤ volume S * ENNReal.ofReal (2*B) := by
  refine outer hb (fun U hu ho => event_limit (fun n => (hf n _).trans (Pilot.area U B)) ?_)
  rintro p ⟨⟨x,hx,ht⟩,hh⟩
  exact (ht.eventually (ho.mem_nhds (hu hx))).and hh

theorem avoids (hf : ∀ n, ∀ U, volume (F n ⁻¹' U) ≤ volume U) (hs : volume S = 0) :
    ∀ᵐ p ∂volume, ∀ x, Tendsto (fun n => F n p 0) atTop (𝓝 x) →
      (∃ B, ∀ᶠ n in atTop, |F n p 1| ≤ B) → x ∉ S := by
  have h (k : ℕ) : ∀ᵐ p ∂volume, p ∉ Ends F S (k+1) :=
    ae_iff.mpr (by simpa [hs] using bound hf S (show 0 < (k:ℝ)+1 by positivity))
  filter_upwards [ae_all_iff.mpr h] with p hp x ht he hx
  obtain ⟨B,hB⟩ := he
  obtain ⟨k,hk⟩ := exists_nat_gt B
  exact hp k ⟨⟨x,hx,ht⟩,hB.mono fun _ hn => by linarith⟩

/-- The same bound holds on the cylinder with no winding factor.
The integer lift can vary with the observer. -/
theorem wrapped (hp : 0 < P) (hf : ∀ n, Pilot.Lift P (F n)) (S : Set ℝ) (hb : 0 < B) :
    volume {p ∈ Pilot.cell P 0 | (∃ x ∈ S, ∃ k : ℤ,
      Tendsto (fun n => F n p 0+k • P) atTop (𝓝 x)) ∧
      ∀ᶠ n in atTop, |F n p 1| ≤ B} ≤ volume S * ENNReal.ofReal (2*B) := by
  refine outer hb (fun U hu ho => event_limit (fun n => (hf n).loss hp U B) ?_)
  rintro p ⟨hc,⟨x,hx,k,ht⟩,hh⟩
  filter_upwards [ht.eventually (ho.mem_nhds (hu hx)),hh] with n hn hv
  exact ⟨hc,k,hn,by simpa [Pilot.jump,Pilot.pair] using hv⟩

end
end Tidal.Arrivals
