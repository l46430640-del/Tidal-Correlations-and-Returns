import Tidal.Sundial.Simple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

open Residue Optics
variable {ι : Type} {j : ι → ℕ} {τ : ι → ℝ} {l : Filter ι}

theorem critical {s : Scale ι} (r : Visit s a j τ C)
    (hv : Geodesic a.o γ v) (hm : moving a.o c (γ 0) (v 0)) :
    Read s (fun i => balance (matrix a.o γ v (τ i))-1) 0 := by
  let p := Particle.reduce a.o γ v
  obtain ⟨_,_,z,_,h,m,l⟩ := r.read p
  have hs := simple h.sweep m.unit_sq h.threshold
  obtain ⟨i,hi⟩ := r.window.exists
  obtain ⟨_,hf⟩ := (represent hi.tail hv hm).boost l l.initial
  have hp : Read s (fun i => balance (imageAt a (momentum a.o c γ v) p (τ i))) 1 := by
    rcases identify m h.sweep with hn|hn
    · exact power_of m hf (r.light p) (axes m h.sweep hn h.sweep.sum) hs.xy
    exact power_of m hf (r.light p) (axes m h.sweep hn ((add_comm ..).trans h.sweep.sum)) hs.xz
  refine (hp.eq_of_sub (Read.one _) rfl).congr ?_
  filter_upwards [r.window] with i hi
  rw [← image_eq hv c (hv.zero.ge.trans (active hi.arc))]
  rfl

theorem balance_time (ht : Tendsto (current (fun _ => a) j) l atTop)
    (hw : ∀ᶠ i in l, Window a (j i) (τ i) C)
    (hv : Geodesic a.o γ v) (hm : moving a.o c (γ 0) (v 0)) :
    Accurate l (fun i => a.o.T (τ i)) (fun i => balance (matrix a.o γ v (τ i))) := by
  exact accurate ht hw fun _ _ r => critical r hv hm

end
end Tidal.Sundial
