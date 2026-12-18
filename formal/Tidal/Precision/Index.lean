import Tidal.Precision.Fringe

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}

variable {M : ι → Mat} {u : ι → ℝ} {D : s.K}

private theorem near_one (hf : Read s u 1) (h : ∀ᶠ i in s.u, 0 ≤ u i) :
    Read s (fun i => √(u i)) 1 := by
  obtain ⟨a,ha,hn,he⟩ := hf.sqrt h
  rwa [← (sq_eq_sq₀ hn zero_le_one).mp (he.trans (one_pow 2).symm)]

theorem half (hu : Read s u 0) (hp : ∀ᶠ i in s.u, 0 < u i)
    (hd : 0 < D) (h : Read s (fun i => contrast (M i) / u i ^ 4) (2*D)) :
    Read s (fun i => radius (M i) / u i ^ 4) D := by
  have hb : Read s (fun i => contrast (M i)) 0 := by
    have hw := h.mul (hu.pow 4)
    rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at hw
    exact hw.congr (hp.mono fun _ hi => div_mul_cancel₀ _ (pow_ne_zero _ hi.ne'))
  have hn : ∀ᶠ i in s.u, 0 < power (M i) := by
    filter_upwards [h.positive (by positivity)] with i hi
    refine (pos _).lt_of_ne fun he => ?_
    simp [contrast,← he] at hi
  have hh := (Read.one s).sub (hb.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  have hv := near_one hh ((hh.positive one_pos).mono fun _ hi => hi.le)
  have hg := (Read.two s).mul ((Read.one s).add hv)
  rw [one_add_one_eq_two,← sq] at hg
  obtain ⟨y,hy,hy₀,hy₂⟩ := hg.sqrt ((hg.positive (by positivity)).mono fun _ hi => hi.le)
  rw [(sq_eq_sq₀ hy₀ two_pos.le).mp hy₂] at hy
  have ht := h.div hy two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ht
  refine ht.congr ?_
  filter_upwards [hn] with i hi
  rw [formula hi,div_right_comm]

def tolerance (M : Mat) := coefficient M (early M)/(result M (early M)).G^2

structure Model (s : Scale ι) (M : ι → Mat) (u : ι → ℝ) (D : s.K) : Prop where
  positive : 0 < D
  boost : Read s u 0
  fast : ∀ᶠ i in s.u, 0 < u i
  gain : Read s (fun i => u i^2 * (result (M i) (early (M i))).G) 1
  prefactor : Read s (fun i => coefficient (M i) (early (M i))) D
  limit : Read s (fun i => radius (M i) / u i ^ 4) D

theorem Model.measured (p : Model s M u D) :
    Read s (fun i => radius (M i)/tolerance (M i) - 1) 0 := by
  have ht := (p.limit.mul (p.gain.pow 2)).div p.prefactor p.positive.ne'
  rw [one_pow,mul_one,div_self p.positive.ne'] at ht
  refine (ht.eq_of_sub (Read.one s) rfl).congr ?_
  filter_upwards [p.fast] with i hi
  unfold tolerance
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by rfl,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hi.ne')]
  rw [div_div_eq_mul_div]

theorem Model.small (p : Model s M u D) : Read s (fun i => radius (M i)) 0 := by
  have ht := p.limit.mul (p.boost.pow 4)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at ht
  exact ht.congr (p.fast.mono fun _ hi => div_mul_cancel₀ _ (pow_ne_zero _ hi.ne'))

end
end Tidal.Precision
