import Tidal.Transits.Optional

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open BianchiIX
variable {E : Set ℝ} {F : ℝ → ℝ} {R L : ℕ → ℝ} {J : ℕ → ℕ}
  {V : ℝ → Particle.Velocity}

open Spectral

theorem rest {r : Polar} {ℓ : ℝ} {v : Particle.Velocity} (hv : v.unit) :
    ratio (Boost.rest r ℓ v) = ratio (physical r ℓ) := by
  have hh : Eigen (Boost.rest r ℓ v) = Eigen (physical r ℓ) :=
    funext fun z => propext (similar (Boost.orthogonal hv) _ z)
  rw [ratio,ratio,moduli,moduli,hh]

/-- The precision bound holds over the whole closed sampling
interval, uniformly over all unit boosts. -/
theorem entire (ha : Controlled a C) (h : Path a.o γ δ) {d : ℝ} (hd : d < 2) :
    ∀ᶠ i in atTop, 1/2 < a.r i → ∀ t ∈ strip a γ i, ∀ v : Particle.Velocity, v.unit →
      |Spectral.ratio (Boost.rest (body a γ t) (lapse a.o t (γ t)) v)-q a.r i| ≤
        exp (-(d*a.T i)) := by
  let L (i : ℕ) := {t : ℝ | 1/2 < a.r i ∧ t ∈ strip a γ i}
  let K (i : ℕ) (t : ℝ) (v : Particle.Velocity) :=
    |Spectral.ratio (Boost.rest (body a γ t) (lapse a.o t (γ t)) v)-q a.r i| ≤
      exp (-(d*a.T i))
  have hh (i : ℕ) : ∃ t : ℝ, (1/2 < a.r i → (strip a γ i).Nonempty → t ∈ strip a γ i) ∧
      ((∀ v : Particle.Velocity, v.unit → K i t v) → ∀ u ∈ L i, ∀ v : Particle.Velocity,
        v.unit → K i u v) := by
    by_cases hb : ∀ u ∈ L i, ∀ v : Particle.Velocity, v.unit → K i u v
    · by_cases he : (strip a γ i).Nonempty
      · exact ⟨he.some,fun _ _ => he.some_mem,fun _ => hb⟩
      exact ⟨0,fun _ h => False.elim (he h),fun _ => hb⟩
    push Not at hb
    obtain ⟨t,ht,v,hv,hd⟩ := hb
    exact ⟨t,fun _ _ => ht.2,fun h => False.elim (hd (h v hv))⟩
  choose T ht hT using hh
  have he : ∀ᶠ i in atTop, 1/2 < a.r i → T i ∈ strip a γ i := by
    filter_upwards [spans h ha] with i hi hr
    exact ht i hr (nonempty_Icc.mpr (hi.earlier hi.negative (hi.positive hr)).le)
  let V : ℝ → Particle.Velocity := fun _ => ⟨1,0,0,0⟩
  have hv : ∀ t, (V t).unit := by intro t; norm_num [V,Particle.Velocity.unit]
  have hw := (Transits.choose he).precise ha h (.of_forall hv) d hd
  filter_upwards [hw] with i hi hr t hg v hu
  refine hT i ?_ t ⟨hr,hg⟩ v hu
  intro w hw'
  rw [Function.comp_apply,chooseTime,if_pos hr,reading,rest (hv (T i))] at hi
  unfold K
  rw [rest hw']
  exact hi

end
end Tidal.Transits
