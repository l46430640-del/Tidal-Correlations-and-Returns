import Tidal.Returns.Poles
import Tidal.Records.Laws
import Tidal.Chronicles.Interleave

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

open Chronicles Records
variable {J B : Set ℝ} {X M : Bool → ℝ}

/-- Use the actual length in the marked solution. Each pole can
choose a different threshold. -/
def uphill (s : Model) (z L : ℝ) :=
  {T | Replica.length s z T = L ∧ 0 < deriv (Replica.length s z) T}

def pole (s : Model) (z T : ℝ) := Latitude.recover (s.index (T,z)).re

def threshold (r : Reference) (L : ℝ) := L/exp (r.F/2)

theorem ascending (h : Normal s r z) :
    ∀ᶠ t in atTop, 0 < deriv (Replica.length s z) (r.clock t) ↔
      0 < deriv (fun u => Frame.U r.o u (r.angle z)) t := by
  filter_upwards [h.local_copy,eventually_gt_atTop r.o.a] with t ht ha
  have he : ∀ᶠ T in 𝓝 (r.clock t), Replica.length s z T =
      exp (r.F/2)*Frame.U r.o (r.time T) (r.angle z) := by
    filter_upwards [ht] with T hu
    have hv := hu.1.length
    rwa [Reference.site,Reference.right hu.2.le] at hv
  have hd := Frame.du (r.time_mem (r.clock t)) (r.angle z)
  have hk := (((hd.comp _ (Reference.time_own ha)).const_mul (exp (r.F/2))).congr_of_eventuallyEq he).deriv
  rw [hk,Reference.left ha.le,(Frame.du ha.le _).deriv,mul_pos_iff_of_pos_left (exp_pos _),
    mul_pos_iff_of_pos_right (inv_pos.mpr (r.o.npos ha.le))]

theorem level (h : Normal s r z) (L : ℝ) :
    Match r (Chronicles.level r.o (r.angle z) (threshold r L))
      (poleReading r.o (r.angle z)) (uphill s z L) (pole s z) := by
  constructor
  · filter_upwards [ascending h,h] with t hd ht
    simp only [Chronicles.level,Latitude.Up,uphill,mem_ofPred_eq,hd]
    change _ ↔ s.U (r.site t z) = L ∧ _
    rw [ht.length,threshold,eq_div_iff (exp_pos _).ne',mul_comm _ (exp _)]
  filter_upwards [h] with t ht
  change _ = Latitude.recover (s.index (r.site t z)).re
  rw [signal ht]
  rfl

def Half (s : Model) (z L : ℝ) (D : ℝ → ℝ) :=
  ∀ u v : ℝ, 1 ≤ u → u ≤ v → ∀ B : Set ℝ, Ioo u v ⊆ B → B ⊆ Icc u v →
    Latitude.Frequency (Transits.samples (uphill s z L) (pole s z) B) D (3*(log v-log u)/π^2)

theorem half {i : Bool} (h : Normal s r z) (hg : Generic.Survey r.o C)
    (hp : Latitude.Pole i (r.angle z)) (hL : 0 < L) :
    Half s z L log ∧ ∀ τ > 0, Half s z L (proper (Replica.left s z) τ) := by
  have hh := level h L
  have hf (D : ℝ → ℝ)
      (hd : Tendsto (fun t => D (r.clock t)/log (r.o.T t)) atTop (𝓝 1)) : Half s z L D :=
    fun _ _ hu hv _ hl hu' => frequency (hh.sample _) (Summits.transfer
      (Chronicles.half hg hp (show 0 < threshold r L from div_pos hL (exp_pos _))
        one_pos hu hv hl hu').1 hd)
  exact ⟨hf _ (Records.scale r),fun τ hτ => hf _ (normal_scale h hg τ hτ)⟩

end
end Tidal.Returns
