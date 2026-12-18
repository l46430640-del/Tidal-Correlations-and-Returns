import Tidal.Instant.Transit

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! During this interval the density changes negligibly. The
same is true of the angular coordinate and its conjugate momentum,
by the integrated geodesic estimates. -/

variable {ι : Type} {s : Scale ι} {o : Orbit} {a : Mark} {p : ℝ → Plane}
  {C : ℝ} {t u : ι → ℝ} {H P n : s.K}

theorem horizon (r : Local s o t H) : Read s (fun i => budget o (t i)) 0 := by
  have ht : Read s (fun i => exp (-(o.T (t i)/2))) 0 := by
    apply tiny (by norm_num : (0:ℝ)<1/2)
    filter_upwards [r.starts] with i hi
    linarith only [hi.large]
  simpa only [mul_zero] using! (Read.two s).mul ht

namespace Traveller
variable (p₀ : Traveller o a p C) (r : Local s o t H)
include p₀ r

theorem angle (hu : Beyond s o t u) :
    Read s (fun i => cos (p (u i) 0)-cos (p (t i) 0)) 0 := by
  apply squeezed (horizon r)
  filter_upwards [r.starts,hu] with i hi hh
  exact (abs_cos_sub_cos_le ..).trans ((p₀.flight.causal p₀.tail hi.active hh.1).trans
    (sub_le_self _ (reach_pos _).le))

theorem impulse (hu : Beyond s o t u) (hn : Read s (fun i => o.n (t i)) n) :
    Read s (fun i => p (u i) 1 - p (t i) 1) 0 := by
  have h₀ := hn.eq_of_sub (r.density hu hn) rfl
  have hh := (Read.const s (M a)).mul ((horizon r).add ((Read.two s).mul h₀))
  rw [mul_zero,zero_add,mul_zero] at hh
  apply squeezed hh
  filter_upwards [r.starts,hu] with i hi he
  rw [abs_sub_comm]
  refine (momentum_drift p₀.tail p₀.flight (p₀.flight.zero.ge.trans hi.active) he.1).trans ?_
  unfold drift
  have hp : 0 ≤ budget o (u i) := (reach_pos _).le
  linarith only [mul_nonneg (M_pos a).le hp]

theorem packet_equal (hu : Beyond s o t u) (hn : Read s (fun i => o.n (t i)) n)
    {w : s.K} (hw : Read s (fun i => packet o a p (t i)) w) :
    Read s (fun i => packet o a p (u i)) w := by
  obtain ⟨y,hy,he⟩ := p₀.energy r hu
  obtain ⟨ρ,hρ,h₁⟩ := p₀.momentum r r.initial hw
  obtain ⟨σ,hσ,h₂⟩ := p₀.momentum r hu he
  have hd := (hσ.sub hρ).only (p₀.impulse r hu hn)
  have hp := hw.nonneg ((r.active r.initial).mono fun _ hi => (W_pos _ _ _ (back_good hi)).le)
  have eq := (sq_eq_sq₀ hy.le hp).mp (h₂.trans
    ((congrArg (· ^ 2) (sub_eq_zero.mp hd)).trans h₁.symm))
  exact eq ▸ he

theorem boost (hu : Beyond s o t u) :
    ∃ σ, Optics.Fast s (fun i => velocity o a p (u i)) σ := by
  let v := fun i => velocity o a p (u i)
  have hv : ∀ᶠ i in s.u, (v i).unit :=
    (r.active hu).mono fun _ h => Particle.unit h _ _ _
  obtain ⟨w,hp,hw⟩ := p₀.energy r hu
  obtain ⟨ρ,hρ,he⟩ := p₀.momentum r hu hw
  have hi : Read s (fun i => (v i).b/(v i).G) (ρ/w) :=
    (hρ.div hw hp.ne').congr ((r.active hu).mono fun _ h => angular_eq h _ _ _)
  have hl : (ρ/w)^2 = 1 := by rw [div_pow,he,div_self (he ▸ (pow_pos hp 2).ne')]
  have hz := (Read.one s).sub (hi.pow 2)
  rw [hl,sub_self] at hz
  have hs (f : ι → ℝ) (hf : ∀ i, f i^2 ≤ 1+(v i).x^2+(v i).y^2) :
      Read s (fun i => f i/(v i).G) 0 := by
    have hh : Read s (fun i => (f i/(v i).G)^2) 0 := by
      refine squeezed hz ?_
      filter_upwards [hv] with i hj
      have hg := hj.1
      rw [abs_of_nonneg (sq_nonneg _),div_pow,div_pow,
        le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
      linarith only [hf i,hj.2]
    obtain ⟨d,hd,hd'⟩ := hh.of_square
    rwa [sq_eq_zero_iff.mp hd'] at hd
  exact ⟨_,hv,hl,hs (fun _ => 1) (by intro i; nlinarith [sq_nonneg (v i).x,sq_nonneg (v i).y]),
    hs (fun i => (v i).x) (by intro i; linarith [sq_nonneg (v i).y]),
    hs (fun i => (v i).y) (by intro i; linarith [sq_nonneg (v i).x]),hi⟩

end Traveller

end
end Tidal.Instant
