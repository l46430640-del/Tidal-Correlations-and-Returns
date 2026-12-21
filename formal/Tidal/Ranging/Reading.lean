import Tidal.Ranging.Report

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Letter.Tilt

def earlier (a : Train) (i : ℕ) (t : ℝ) := min (a.T i) (a.o.T t)

structure Reading (a : Train) (i : ℕ) (t θ K : ℝ) : Prop where
  drift : |a.o.s t| ≤ K*log (a.T i)
  nonzero : S (pose a.o t θ) ≠ 0
  index : ∀ σ, weight σ*|spread σ-q a.r i| ≤ exp (K*log (a.T i))*
    (exp (-2*earlier a i t)+‖σ-S (pose a.o t θ)‖)
  all : ∀ V : Particle.Velocity, V.unit →
    let r := Spectral.ratio (Boost.rest (pose a.o t θ) (lapse a.o t θ) V)
    spread (S (pose a.o t θ)) = r ∧ |r-q a.r i| ≤ exp (K*log (a.T i)-2*earlier a i t) ∧
      ∀ m n : ℕ, 0 < m → 0 < n →
        (m:ℝ)*n ≤ exp (2*earlier a i t-(K+4)*log (a.T i)) →
        SameSide r (q a.r i) (m/n) ∧ SameSide (1/a.r i) (q a.r i) (m/n)

theorem Point.Report.read {p : Point C δ} (h : p.Report K) :
    Reading p.a p.j p.t p.θ K :=
  ⟨h.brief,h.nonzero,h.index,h.unit⟩

end
end Tidal.Ranging
