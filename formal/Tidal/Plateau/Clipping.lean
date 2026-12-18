import Tidal.Sensor.Ratio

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
  obtain ⟨X,h,z,n,p,M,_⟩ := (r.visit_at hf).read b.particle
  obtain ⟨ci,cj,pi,pj⟩ := read_coeff (b := b) (f := f) p M
  have d := ((CRead.ofNat s 27).mul (cj.pow 2)).div
    ((CRead.ofNat s 4).mul (ci.pow 3)) (mul_ne_zero (by norm_num) (pow_ne_zero _ pi))
  have a := same he hμ.low d
  have hd := div_ne_zero (mul_ne_zero (by norm_num : (27:Z s.K) ≠ 0) (pow_ne_zero 2 pj))
    (mul_ne_zero (by norm_num : (4:Z s.K) ≠ 0) (pow_ne_zero 3 pi))
  have hn := (a.nonzero hd).and (d.nonzero hd)
  refine ⟨hn,?_⟩
  let k := fun i => S (here b f i)/σ i
  have hδ : CFast s μ (fun i => k i-1) := by
    refine CFast.cancel ?_ a hd
    apply he.neg.congr
    filter_upwards [hn] with i hi
    unfold k
    rw [sub_mul,one_mul,neg_sub,div_mul_cancel₀ _ hi.1]
  have hδ' {F : ℕ → ℂ} {v : Z s.K} (hF : CRead s F v) :
      CFast s μ (fun i => k i*F i-F i) :=
    (hδ.mul hF).congr (.of_forall fun _ => by ring)
  apply (plateau r hμ hf (I := fun i => k i*firstC b f i) (J := fun i => k i*secondC b f i)
    (hδ' ci) (hδ' cj)).2.congr
  filter_upwards [hn,ci.nonzero pi,cj.nonzero pj] with i hi h₁ h₂
  have hk : k i ≠ 0 := div_ne_zero hi.2 hi.1
  have ha : Pencil.index (k i*firstC b f i) (k i*secondC b f i) = S (here b f i)/k i := by
    change _ = Pencil.index (firstC b f i) (secondC b f i)/k i
    unfold Pencil.index
    field_simp
  rw [ha,show S (here b f i)/k i = σ i from div_div_cancel₀ hi.2]

end Tilt

end
end Tidal.Letter
