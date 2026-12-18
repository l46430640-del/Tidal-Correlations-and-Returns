import Tidal.Rest.Identity

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant
open Spectral
open scoped Matrix

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b c d : s.K}
  {v : ι → Velocity} {ℓ H₀ : ι → ℝ} {f g u : ι → ℂ} {low : Bool}

namespace Slow
variable (p : Slow s v)
include p

theorem gain (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hs : ∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low) (hz : z ≠ 0)
    (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (hf : CRead s f (leading H P h z a b)) (hg : CRead s g (side H P h z d))
    (hu : CRead s u (side H P h z c)) :
    Read s (fun i => (instrument r ℓ v i low).G) 1 := by
  obtain ⟨hd,hn,hh⟩ := positions m e hz hc
  have hi := instrument_eq m.valid hl p.unit hs
  rcases hn with hn|hn
  · obtain ⟨h₁,h₂,h₃⟩ := p.readings (axes m e hn hh) hf hg hu hd
    have he := ((((Read.one s).add h₁).add h₂).add h₃).div (Read.four s) (by norm_num)
    norm_num at he
    exact he.congr (hi.mono fun _ h => by simp only [h])
  have hs' : Simple _ _ _ := ⟨hd.xz,hd.xy,hd.yz.symm⟩
  obtain ⟨h₁,h₃,h₂⟩ := p.readings (axes m e hn ((add_comm ..).trans hh)) hf hu hg hs'
  have he := ((((Read.one s).add h₁).add h₂).add h₃).div (Read.four s) (by norm_num)
  norm_num at he
  refine he.congr ?_
  filter_upwards [hi] with i hi
  rw [hi,flip _ (f i) (u i) (g i),flip _ (g i) (f i) (u i),flip _ (u i) (g i) (f i)]

theorem units (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hl : ∀ᶠ i in s.u, 0 < ℓ i) (hH : Read s H₀ H) (hz : z ≠ 0)
    (hy : (point H P h z).re = Pencil.center a b (mate low a b))
    (hq : Read s (fun i => Instant.shape (screen r ℓ v i) low) q) :
    (∀ᶠ i in s.u, finite (screen r ℓ v i) low) ∧
    Read s (fun i => (instrument r ℓ v i low).G) 1 ∧
    Read s (fun i => unitTime (Instant.shape (screen r ℓ v i) low) (instrument r ℓ v i low) low*
      (H₀ i/ℓ i)) 1 := by
  obtain ⟨f,g,u,hs,hf,hg,hu⟩ := selectStar m e hz low hy
  have hc := options low a b
  obtain ⟨l,hp,hm,he⟩ := magnitude m e p.unit hl hs (hc.imp And.left And.left) hu hH
  rw [hy] at he
  have hG := p.gain m e hl hs hz hc hf hg hu
  have ha : Read s (fun i => Optics.amp (v i)^2*(instrument r ℓ v i low).G) 1 := by
    simpa only [Optics.amp,div_one,one_pow,mul_one] using
      (((Read.one s).div p.G one_ne_zero).pow 2).mul hG
  have ht := restore hq e.toShape hp he p.unit hl (hH.positive e.pos) hm ha
  have hh := ht.div p.G one_ne_zero
  rw [div_one] at hh
  refine ⟨?_,hG,hh.congr ?_⟩
  · filter_upwards [hs,m.valid,hl,p.unit] with i hi hv hℓ h₁ using
      ⟨_,_,_,arrive hi hv hℓ h₁⟩
  filter_upwards [p.unit] with i hi
  have hv := hi.1
  unfold normal
  field_simp

end Slow

end
end Tidal.Rest
