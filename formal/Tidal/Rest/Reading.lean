import Tidal.Rest.Scale

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! Reconstruct the lapse profile from the height. Reversing
the initial sign of p just interchanges the two beams. -/

def fraction (q : ℝ) (low : Bool) := position q low/κ q

def estimate (M : Mat) (low : Bool) :=
  let q := shape M low
  unitTime q (result M low) low * integral (κ q) (fraction q low)

/-- A decision based entirely on the measured projectors. -/
def forecast (M : Mat) (low : Bool) :=
  if (result M low).G < 2 then estimate M low else prediction M low

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}
variable {b : Train} {a : Mark} {C : ℝ} {j : ι → ℕ} {low : Bool} {p : ℝ → Plane}

/-- The rest kernel applies throughout the sweep wherever the
signed tilt lies strictly between zero and one. -/
theorem fit_at {x : Core s.K} {z n : s.K} {k y : ι → ℝ}
    (hv : View s (fun _ => b) j x t (fun i => p (t i) 0) h z)
    (m : Sample s (fun i => sampleAt b p (t i)) n x.H 0 x.P h z)
    (hp : 0 < x.y h) (hk : x.y h < x.k) (hr : Read s k x.k)
    (ht : Read s y (x.y h/x.k)) :
    ∃ ε, Fit s b.o (fun y => p y 0) t k y
      x.H x.k (x.y h/x.k) ε := by
  have he := hv.sweep
  have h₀ := div_pos hp he.radius
  have h₁ := (div_lt_one he.radius).mpr hk
  have hs : ∀ᶠ i in s.u, Range (k i) (y i) := by
    filter_upwards [hr.positive he.radius,((Read.two s).mul hr).lt (Read.one s)
      (sub_pos.mp he.small),ht.positive h₀,ht.lt (Read.one s) h₁] with i h1 h2 h3 h4
    exact ⟨h1.le,h2.le,h3.le,h4.le⟩
  have hd : ∃ ε : ℝ, |ε| = 1 ∧ x.P = 2*s.embed ε*x.k*x.H ∧ h = s.embed ε*(x.y h/x.k) := by
    have hH := he.pos
    have hr := he.radius
    have hl : x.P^2 = (2*x.k*x.H)^2 := by
      rw [← he.equation,mul_assoc _ x.α x.β,he.product]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl with ha|ha
    · refine ⟨1,by simp,by rw [map_one,mul_one,ha],?_⟩
      rw [map_one,one_mul,Core.y,ha]
      field_simp
    refine ⟨-1,by simp,by rw [map_neg,map_one,ha]; ring,?_⟩
    rw [map_neg,map_one,Core.y,ha]
    field_simp
  obtain ⟨ε,hε,he₁,he₂⟩ := hd
  refine ⟨ε,hε,hs,hr,ht,?_,?_⟩
  · rw [← he₁]; exact m.rP
  rw [← he₂]; exact m.rh

theorem fit {x : Core s.K} {z n : s.K} {q : ι → ℝ}
    (hv : View s (fun _ => b) j x t (fun i => p (t i) 0) h z)
    (m : Sample s (fun i => sampleAt b p (t i)) n x.H 0 x.P h z)
    (hy : x.y h = Pencil.center x.α x.β (mate low x.α x.β))
    (hp : 0 < x.y h) (hk : x.y h < x.k) (hq : Read s q x.q) :
    ∃ ε, Fit s b.o (fun y => p y 0) t (fun i => κ (q i)) (fun i => fraction (q i) low)
      x.H x.k (x.y h/x.k) ε := by
  obtain ⟨hr,_,_,hu⟩ := recalculate hq hv.sweep.toShape low
  rw [← hy] at hu
  exact fit_at hv m hp hk hr (hu.div hr hv.sweep.radius.ne')

end
end Tidal.Rest
