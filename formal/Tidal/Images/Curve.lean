import Tidal.Images.Law
import Tidal.Transits.Record
import Tidal.Replica.Exponents

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

open Turn Tidal.Frame Tidal.Data Pulse Tides Residue Passage Panorama
open Zoom (Side)
variable {γ : ℝ → ℝ} {δ t : ℝ} {p : ℕ → ℕ}

abbrev Triple := ℂ × ℂ × ℝ
def curve (x : ℝ) : Triple :=
  (Ranks.Kasner x,Ranks.Kasner (x-1),Passage.integral x)

def sensor (a : Train) (γ : ℝ → ℝ) (s : Side) (i : ℕ) :=
  let t := endpoint a i s
  special (Surge.observation a.o t (γ t))

def triple (a : Train) (γ : ℝ → ℝ) (i : ℕ) : Triple :=
  (sensor a γ .incoming i,sensor a γ .outgoing i,Passage.measured a i γ)

theorem kasner : Continuous Ranks.Kasner := by
  unfold Ranks.Kasner
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  have h : 0 < 1+x*(1+x) := by nlinarith [sq_nonneg (x+1/2)]
  positivity

theorem logarithm : Continuous Passage.integral := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h1 : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
  have h2 : 0 < x^2-x+1 := by nlinarith [sq_nonneg (x-1/2)]
  unfold Passage.integral
  fun_prop (disch := positivity)

theorem continuous : Continuous curve :=
  (Complex.continuous_ofReal.comp kasner).prodMk
    ((Complex.continuous_ofReal.comp (kasner.comp (continuous_id.sub (continuous_const (y := (1:ℝ)))))).prodMk logarithm)

theorem radial (ha : Controlled a C) : Latitude.Accurate a (Q a) := by
  apply Latitude.by_start ha
  intro s hu e
  obtain ⟨x,m⟩ := e.base
  exact m.read_q.eq_of_sub (m.shadow e) rfl

theorem phase (ha : Controlled a C) (hr : Latitude.Accurate a r) (hp : Tendsto p atTop atTop)
    (hx : Tendsto (r ∘ p) atTop (𝓝 x)) :
    Tendsto (Q a ∘ p) atTop (𝓝 x) := by
  have he := ((radial ha).limit.sub hr.limit).comp hp
  have ht := he.add hx
  rw [sub_self,zero_add] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply]
  ring

end
end Tidal.Images
