import Tidal.Summits.Inverse
import Tidal.Summits.Values

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
variable {A : ι → Train} {J : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}

open Panorama

def decode (b : Bool) (o : Orbit) (t θ : ℝ) :=
  parameter (if b then normal o t θ else scalar o t θ)

theorem recovery (e : Epoch s A J C) (p : Anchor s A J m)
    (hw : ∀ᶠ i in s.u, Window (A i) (J i) (T i) C)
    (hp : ∀ᶠ i in s.u, Peak (A i) (J i) (T i) (Θ i)) (b : Bool) :
    Fast s (Sharp.rate s A J T) (fun i =>
      decode b (A i).o (T i) (Θ i) - q (A i).r (J i)) := by
  have hh := p.pos
  have hn := p.sweep.nz
  obtain ⟨E,V,W⟩ := powers e p hw
  have L := (Near.fixed (Sharp.rate s A J T) (Read.ofNat s 3)).mul E.sq
  have hr : ∀ᶠ i in s.u, 1 < ratio (A i) (J i) := .of_forall fun i => one _ _
  have hq := Sharp.reciprocal e p T
  have goal : Fast s (Sharp.rate s A J T) (fun i =>
      decode b (A i).o (T i) (Θ i)-Q (A i) (J i)) := by
    cases b
    · have hm := hp.mono fun _ h => (scalar_eq h).1
      refine invert p hm (from_mix hm hr ?_)
      have ht := (V.sub L).div ((Near.fixed _ (Read.ofNat s 6)).mul W.absolute) (by positivity)
      apply ht.error.congr
      filter_upwards [hp] with i hi
      rw [if_neg (by decide : false ≠ true),(scalar_eq hi).2,← odd_mix]
      rfl
    have hm := hp.mono fun _ h => (normal_eq h).1
    refine invert p hm (from_mag hm hr ?_)
    apply (V.div L (by positivity)).error.congr
    filter_upwards [hp] with i hi
    rw [if_pos rfl,(normal_eq hi).2,← even_mag]
    rfl
  apply (goal.add hq).congr
  exact .of_forall fun i => sub_add_sub_cancel _ _ _

end
end Tidal.Summits
