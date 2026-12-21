import Tidal.Replica.Rotation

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

open Prism (gap)

theorem entrance (hb : 1 < b) : 1 ≤ gap .incoming b := by
  have hh := zero_lt_one.trans hb
  simp only [gap,Zoom.Side.sign,neg_one_mul,sub_neg_eq_add,le_add_iff_nonneg_right]
  positivity

theorem departure {q : ℝ} (hb : 1 < b) (hq : 1 < q) (he : q ≤ parameter b) :
    (q-1)^2/(1+q^2) ≤ gap .outgoing b := by
  have hp := zero_lt_one.trans hq
  rw [gap,Zoom.Side.sign,one_mul,(Prism.normal_form hb).1,
    le_sub_comm]
  have hq' : 1-(q-1)^2/(1+q^2) = 2*q/(1+q^2) := by field_simp; ring
  rw [hq',div_le_div_iff₀ (by positivity) (by positivity)]
  have h := one_lt_mul_of_lt_of_le hq (hq.le.trans he)
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h.le)]

theorem sweep (z : Train) (hr : z.o = r.o) (s : Model) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (incoming z i) (outgoing z i),
      ∀ x b, Copy s r t x → Estimate z i b →
      let h := tilt (r.o.s t) (r.angle x)
      let a := spin (r.o.s t) (r.angle x)
      Prism.Twin (expansionMatrix s r t x) (s.pi (r.site t x)) (curvature s r t x)
        (major b) (1/b) (Pulse.dir z i*radius b*h)
        (Prism.oriented (Pulse.dir z i) h a) (C*Surge.small z i) := by
  obtain ⟨C,hC,he⟩ := Prism.throughout z
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with i hi t ht x b hc hb
  have h := hc.prism hr (hi t ht (r.angle x) b hb)
  rwa [hr] at h

theorem ends (z : Train) (hr : z.o = r.o) (s : Model) (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    ∃ C D L : ℝ, 1 ≤ C ∧ 0 < D ∧ 1 ≤ L ∧ ∀ᶠ i in atTop, ∀ x b,
      δ ≤ |sin (r.angle x)| → Estimate z i b → ∀ σ : Zoom.Side,
      let t := endpoint z i σ
      Copy s r t x →
      Prism.Matched (s.pi (r.site t x)) (Prism.powers σ (parameter b))
        (3*(L*tolerance z i δ)) ∧
      (d ≤ gap σ b → Prism.Readings (s.index (r.site t x))
        (Optics.balance (s.physical (r.site t x))) b
        (C*tolerance z i δ) (D*tolerance z i δ^2) σ) := by
  obtain ⟨C,D,hC,hD,h⟩ := Prism.readings z hδ hd
  obtain ⟨L,hL,hv⟩ := Prism.windows z hδ
  refine ⟨C,D,L,hC,hD,hL,?_⟩
  filter_upwards [h,hv] with i hi he x b hx hb σ t hc
  have hm := (hc.prism hr (he (r.angle x) b hx hb σ)).exponents
  rw [Prism.limits hb.large σ] at hm
  exact ⟨hm,fun hg => hc.readings hr (hi (r.angle x) b hx hb σ hg)⟩

end
end Tidal.Replica
