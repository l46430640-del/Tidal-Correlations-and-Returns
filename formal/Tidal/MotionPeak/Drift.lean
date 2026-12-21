import Tidal.MotionPeak.Budget

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {b r x y : ℝ}

theorem travel (h : Tail o C) (hb : o.a ≤ b) (hγ : ∀ t ≥ b, ∃ v, HasDerivAt γ v t ∧ |v| ≤ o.R t) :
    ∃ x, Tendsto γ atTop (𝓝 x) ∧ ∀ t ≥ b,
      |γ t-x| ≤ allowance C (o.T t) ∧ |γ t-γ b| ≤ allowance C (o.T b) := by
  have he (r : ℝ) (hr : b ≤ r) (t : ℝ) (ht : r ≤ t) :
      |γ r-γ t| ≤ allowance C (o.T r)-allowance C (o.T t) := by
    apply Liouville.variation (g := fun s => allowance C (o.T s)) ht
    intro u hu
    obtain ⟨v,hv,hv'⟩ := hγ _ (hr.trans hu.1)
    obtain ⟨d,hd,hd'⟩ := charge h (hb.trans (hr.trans hu.1))
    exact ⟨v,d,hv,hd,hv'.trans hd'⟩
  obtain ⟨x,hx,hx'⟩ := Horizon.convergence (A := b) (f := γ) ((small C).comp o.T_atTop)
    (fun r hr t ht => by rw [abs_sub_comm]; exact he r hr t ht)
  refine ⟨x,hx,fun t ht => ⟨hx' _ ht,?_⟩⟩
  rw [abs_sub_comm]
  exact (he b le_rfl t ht).trans (sub_le_self _ ((abs_nonneg _).trans (hx' t ht)))

theorem stay (h : Tail o C) (hb : o.a ≤ b) (hd : 0 < δ)
    (ha : 2*δ ≤ |sin (γ b)|) (hc : allowance C (o.T b) ≤ δ)
    (hγ : ∀ t ≥ b, ∃ v, HasDerivAt γ v t ∧ |v| ≤ o.R t) :
    Transits.Path o γ δ ∧ ∃ x, Tendsto γ atTop (𝓝 x) ∧
      δ ≤ |sin x| ∧ ∀ t ≥ b, δ ≤ |sin (γ t)| ∧ |γ t-x| ≤ allowance C (o.T t) := by
  obtain ⟨x,hx,hx'⟩ := travel h hb hγ
  have hs (t) (ht : b ≤ t) : δ ≤ |sin (γ t)| := by
    have h₁ := (abs_sub_abs_le_abs_sub ..).trans ((abs_sin_sub_sin_le (γ b) (γ t)).trans
      ((abs_sub_comm ..).le.trans ((hx' _ ht).2.trans hc)))
    linarith
  have hl := (eventually_ge_atTop b).mono hs
  exact ⟨Transits.path hd hl ((eventually_ge_atTop b).mono hγ),
    x,hx,ge_of_tendsto (continuous_sin.abs.continuousAt.tendsto.comp hx) hl,
    fun t ht => ⟨hs _ ht,(hx' _ ht).1⟩⟩

theorem angular (h : Geodesic o γ u) (ht : 0 ≤ t) :
    ∃ v, HasDerivAt γ v t ∧ |v| ≤ o.R t := by
  have hr := o.rpos (h.zero.le.trans ht)
  refine ⟨_,h.angle _ ht,?_⟩
  rw [abs_mul,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (slow h ht)

theorem launch (h : Tail o C) (g : Geodesic o γ u) (hd : 0 < δ)
    (ha : 2*δ ≤ |sin (γ 0)|) (hc : allowance C (o.T 0) ≤ δ) :
    Transits.Path o γ δ ∧ ∃ x, Tendsto γ atTop (𝓝 x) ∧
      δ ≤ |sin x| ∧ ∀ t ≥ 0, δ ≤ |sin (γ t)| ∧ |γ t-x| ≤ allowance C (o.T t) :=
  stay h g.zero.le hd ha hc fun _ ht => angular g ht

end
end Tidal.MotionPeak
