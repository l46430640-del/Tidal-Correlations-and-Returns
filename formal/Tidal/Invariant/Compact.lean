import Tidal.Invariant.Family
import Tidal.Returns.AxisTime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

open Turn.State
variable {S : Set (ℝ × State)}

theorem on_slice {κ c : ℝ} {T : ℝ} (h : Reduced.Radial o κ c θ s.P s.g)
    (hT : Landing.clock o κ o.a ≤ T) (x : ℝ) :
    let r := Returns.base o κ c θ
    r.clock (r.time T) = T ∧ Along s r (r.time T) x := by
  let r := Returns.base o κ c θ
  refine ⟨Reference.right hT,fun u hu => ?_⟩
  exact (Returns.represents h).copy ((r.time_mem T).trans hu)
    (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)

/-- Both bounds are determined by the pole data on this slice,
even if the slice precedes the marked Cauchy record in area time. -/
theorem absolute {κ c : ℝ} (h : Returns.Initial s o κ c θ) (T x : ℝ) :
    let y := Returns.state s κ θ T
    let d := Returns.amplitudeSq y
    s.K^4*exp κ^8*gain d ≤ 4*3^7*Turn.State.h y^8*reading s T x ∧
    s.K^4*exp κ^2 ≤ 32*(1+d⁻¹)*√(Turn.State.φ y*(3*Returns.energy y+Turn.State.φ y))*
        Model.R (T,x)^6*‖s.scalar (T,x)‖ ∧
    (3 ≤ d → s.K^4*exp κ^2 ≤ 64*Turn.State.h y^2*Model.R (T,x)^6*‖s.scalar (T,x)‖) := by
  obtain ⟨w,_,hT,hg⟩ := h.entire T
  let r := Returns.base w κ c θ
  obtain ⟨ht,hp⟩ := on_slice hg hT x
  have hh := proper hp
  have hu := physical (hp _ le_rfl)
  have hv : w.a ≤ r.time T := r.time_mem T
  rw [ht] at hh
  rw [Reference.site,ht] at hu
  simp only [Returns.base,Reference.units,strength,zero_div,exp_zero,
    mul_one,mul_pow,← pow_mul] at hh hu
  have he : Returns.energy (chart w (r.time T)) = w.e (r.time T) := by
    rw [Returns.energy,j,show Turn.State.R (chart w (r.time T)) = w.R (r.time T) from w.area_eq hv]
    rfl
  have hφ : Turn.State.φ (chart w (r.time T)) = w.φ (r.time T) := exp_log (w.φpos hv)
  have hy : Returns.state s κ θ T = chart w (r.time T) := (Returns.through_time hg hT).1
  dsimp only
  rw [hy,Returns.chart_amp hv,Flux.chart_h hv,hφ,he]
  refine ⟨hh,hu,fun hd => hu.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (factor_le hv hd) (by positivity)) (norm_nonneg _)

/-- The threshold time and exponential constant are independent of
both initial connections, phase and positive twist normalization. -/
theorem compact (hS : IsCompact S) (he : ∀ p ∈ S, Flux.Active p.2) :
    ∃ c > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ (s : Model) (o : Orbit) (κ d θ x : ℝ),
      (κ,chart o o.a) ∈ S → Returns.Initial s o κ d θ →
      a*(s.K^4*exp κ^2)*T^2 ≤ Model.R (T,x)^6*‖s.scalar (T,x)‖ ∧
      s.K^4*exp κ^8*exp (c*√T)*T^8 ≤ reading s T x := by
  obtain ⟨c,hc,a,ha,hh⟩ := family hS he
  have ht : Continuous (fun p : ℝ × State => p.2 0 + p.1) := by fun_prop
  obtain ⟨B,hB⟩ := (hS.image ht).bddAbove
  refine ⟨c,hc,a,ha,?_⟩
  filter_upwards [hh 1 one_pos,eventually_ge_atTop B] with T hu hT s o κ d θ x hp h
  have hl : s.A ≤ T := h.time.symm.trans_le
    ((hB (show o.T o.a + κ ∈ _ from ⟨_,hp,rfl⟩)).trans hT)
  obtain ⟨hz,hs⟩ := on_slice h.radial (h.time.trans_le hl) x
  have hv := hu _ _ _ _ _ le_rfl hp hz hs
  simpa only [Returns.base,Reference.units,strength,zero_div,exp_zero,
    one_mul,mul_one,mul_pow,← pow_mul] using hv

end
end Tidal.Invariant
