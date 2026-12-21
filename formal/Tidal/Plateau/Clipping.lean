import Tidal.Ranging.Signal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt
open Sharp Tidal.Frame

variable {f : ℕ → ℝ} {X : Core s.K} {h z : s.K}

def here (b : Logbook A C x) (f : ℕ → ℝ) := atPoint (fun _ => b.a) f (b.θ ∘ f)
def base (b : Logbook A C x) := Sharp.start (fun _ => b.a) b.j

/-- Allow the exponential weight to follow the larger of measurement
error and geometric error, without changing the comparison scale. -/
structure Rate (b : Logbook A C x) (s : Scale ℕ) (μ : ℕ → ℝ) : Prop where
  low : ∀ᶠ i in s.u, s.height i ≤ μ i
  high : ∀ᶠ i in s.u, μ i ≤ b.budget s i

variable {μ : ℕ → ℝ}

variable {n : s.K} {I J : ℕ → ℂ}

def firstC (b : Logbook A C x) (f : ℕ → ℝ) i := quad (data (here b f i))
def secondC (b : Logbook A C x) (f : ℕ → ℝ) i := cubic (data (here b f i))

theorem read_coeff (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z) :
    let U := side X.H X.P h z X.β
    let V := side X.H X.P h z X.α
    CRead s (firstC b f) (Pencil.pair U V) ∧ CRead s (secondC b f) (Pencil.prod U V) ∧
      Pencil.pair U V ≠ 0 ∧ Pencil.prod U V ≠ 0 := by
  obtain ⟨hi,hj,_,_,hp⟩ := M.tide p.sweep (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  have hl : 0 < ns (side X.H X.P h z X.β) :=
    ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
      (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  exact ⟨hi,hj,hp,product_ne hl (third_gap p.sweep p.unit)⟩

theorem plateau (r : b.Zoom s) (hμ : Rate b s μ) (hf : ∀ i, f i ∈ b.band i)
    (hi : CFast s μ (fun i => I i - firstC b f i))
    (hj : CFast s μ (fun i => J i - secondC b f i)) :
    (∀ᶠ i in s.u, I i ≠ 0 ∧ J i ≠ 0) ∧
    Fast s μ (fun i => spread (Pencil.index (I i) (J i))-Shadow.q b.a.r (b.j i)) := by
  have e := r.visit_at hf
  obtain ⟨X,h,z,n,p,M,_⟩ := e.read b.particle
  change View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z at p
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  apply Sensor.stability e.epoch p e.window M hz (.of_forall fun i => Sensor.sign (hf i))
    hμ.low _ hi hj
  filter_upwards [r.enough hf,hμ.high,s.top.eventually (eventually_ge_atTop 0)] with i hh hm hp
  exact hm.trans ((le_add_of_nonneg_right hp).trans hh)

/-- A perturbed complex index can be realized by perturbing both
coefficients by the same relative amount. No choice of square root. -/
theorem from_signal (r : b.Zoom s) (hμ : Rate b s μ) (hf : ∀ i, f i ∈ b.band i)
    {σ : ℕ → ℂ} (he : CFast s μ (fun i => σ i-S (here b f i))) :
    (∀ᶠ i in s.u, σ i ≠ 0 ∧ S (here b f i) ≠ 0) ∧
    Fast s μ (fun i => spread (σ i)-Shadow.q b.a.r (b.j i)) := by
  have e := r.visit_at hf
  obtain ⟨X,h,z,n,p,M,_⟩ := e.read b.particle
  change View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z at p
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  apply Ranging.scalar e.epoch p e.window M hz (.of_forall fun i => Sensor.sign (hf i))
    hμ.low _ he
  filter_upwards [r.enough hf,hμ.high,s.top.eventually (eventually_ge_atTop 0)] with i hh hm hp
  exact hm.trans ((le_add_of_nonneg_right hp).trans hh)

end Tilt

end
end Tidal.Letter
