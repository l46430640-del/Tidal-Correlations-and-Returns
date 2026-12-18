import Tidal.Optics.Axes

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! The three normalized Frobenius norms tend to 2,2,0 in
coordinate order. This determines the branch of the clock. -/

variable {ι : Type} {s : Scale ι}
  {m n : ι → Mat} {X Y : Three (Z s.K)}
  {f g u : ι → ℂ} {x y z : Z s.K}
variable {v : ι → Velocity} {σ : s.K}

def sizeOfMode (M : Mat) (v : Velocity) (f g u : ℂ) :=
  amp v^2 * weight (turn v (pol M f g u))

theorem readings (p : Fast s v σ) (h : MRead s m (diag x y z))
    (hf : CRead s f x) (hg : CRead s g y) (hu : CRead s u z) (hs : Simple x y z) :
    Read s (fun i => sizeOfMode (m i) (v i) (f i) (g i) (u i)) 2 ∧
    Read s (fun i => sizeOfMode (m i) (v i) (g i) (u i) (f i)) 2 ∧
    Read s (fun i => sizeOfMode (m i) (v i) (u i) (f i) (g i)) 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := diagonal hs
  obtain ⟨e₁,e₂,e₃⟩ := weights p.light
  have hp := h.projector hf hg hu hs
  have hq := h.projector hg hu hf hs.rotate.rotate
  have hr := h.projector hu hf hg hs.rotate
  rw [h₁] at hp
  rw [h₂] at hq
  rw [h₃] at hr
  have ha := p.weight hp zero_le_two e₁
  have hb := p.weight hq zero_le_two e₂
  have hc := p.weight hr (le_refl 0) e₃
  exact ⟨ha,hb,hc⟩
variable {r : ι → Polar} {a b : s.K}
  {ℓ : ι → ℝ} {low : Bool}

def screen (r : ι → Polar) (ℓ : ι → ℝ) (v : ι → Velocity) (i : ι) :=
  Boost.rest (r i) (ℓ i) (v i)

def instrument (r : ι → Polar) (ℓ : ι → ℝ) (v : ι → Velocity) (i : ι) (low : Bool := false) :=
  result (screen r ℓ v i) low

theorem instrument_eq (hr : (∀ᶠ i in s.u, (r i).valid)) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hv : ∀ᶠ i in s.u, (v i).unit) (hs : ∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low) :
    ∀ᶠ i in s.u, instrument r ℓ v i low =
      ⟨‖factor (r i) (ℓ i) * u i‖,weight (turn (v i) (pol (A (r i)) (u i) (f i) (g i))),
        (1+weight (turn (v i) (pol (A (r i)) (f i) (g i) (u i)))+
          weight (turn (v i) (pol (A (r i)) (g i) (u i) (f i)))+
          weight (turn (v i) (pol (A (r i)) (u i) (f i) (g i))))/4⟩ := by
  filter_upwards [hr,hl,hv,hs] with i hi hℓ hv hh
  rw [instrument,screen,(arrive hh hi hℓ hv).read,extract,gain,film hi hℓ hv,film hi hℓ hv,film hi hℓ hv]

theorem read_gain (hr : ∀ᶠ i in s.u, (r i).valid) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (p : Fast s v σ) (hs : ∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low)
    (hf : Read s (fun i => sizeOfMode (A (r i)) (v i) (f i) (g i) (u i)) 2)
    (hg : Read s (fun i => sizeOfMode (A (r i)) (v i) (g i) (u i) (f i)) a)
    (hu : Read s (fun i => sizeOfMode (A (r i)) (v i) (u i) (f i) (g i)) b)
    (hab : a+b = 2) :
    Read s (fun i => amp (v i)^2*(instrument r ℓ v i low).G) 1 ∧
    Read s (fun i => amp (v i)^2*(instrument r ℓ v i low).m) b := by
  have h := ((((p.inverse.pow 2).add hf).add hg).add hu).div (Read.four s) (by norm_num)
  rw [show (0^2+2+a+b)/4 = 1 by linear_combination hab/4] at h
  have he := instrument_eq hr hl p.timelike hs
  constructor
  · apply h.congr
    filter_upwards [he] with i hi
    rw [hi]
    simp only [sizeOfMode]
    ring
  exact hu.congr (he.mono fun _ hi => by simp only [hi]; rfl)

end
end Tidal.Optics
