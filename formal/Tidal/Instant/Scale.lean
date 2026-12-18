import Tidal.Instant.Formula

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! Restore dimensions only at the last step. In particular
neither the eigenvalue magnitude nor the Lorentz factor is
assumed to grow at most subexponentially. -/

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ H₀ : ι → ℝ} {f : ι → ℝ} {low : Bool}

theorem size_read (hf : Read s f q) (e : Pencil.Shape q k a b)
    {l : s.K} (hl : 0 < l) (he : l^2 = k^2*(chosen low a b*(1-2*Pencil.center a b (mate low a b)))) :
    Read s (fun i => size (f i) low) l := by
  obtain ⟨hk,ha,_,hy⟩ := recalculate hf e low
  have h := ha.mul ((Read.one s).sub ((Read.two s).mul hy))
  have hp : 0 < chosen low a b*(1-2*Pencil.center a b (mate low a b)) :=
    pos_of_mul_pos_right (he ▸ sq_pos_of_pos hl) (sq_nonneg k)
  obtain ⟨d,hd,hd',hh⟩ := h.sqrt ((h.positive hp).mono fun _ h => h.le)
  have h' : k*d = l := (sq_eq_sq₀ (mul_nonneg e.radius.le hd') hl.le).mp
    (by rw [mul_pow,hh,he])
  exact h' ▸ hk.mul hd

def normal (H ℓ : ℝ) (v : Velocity) := v.G*H/ℓ

theorem norm_eq {v : Velocity} {H ℓ : ℝ} (r : Polar) (q : ℝ)
    (hv : v.unit) (hH : 0 < H) (hl : 0 < ℓ) :
    unitTime q (result (Boost.rest r ℓ v) low) low*normal H ℓ v =
      √(size q low/(scaledSize r ℓ v H low*(amp v^2*(result (Boost.rest r ℓ v) low).G))) := by
  have hh := hv.1
  have hn : 0 < normal H ℓ v := by unfold normal; positivity
  rw [unitTime,← sqrt_sq hn.le,← sqrt_mul' _ (sq_nonneg _)]
  congr 1
  unfold scaledSize normal amp
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem restore (hf : Read s f q) (e : Pencil.Shape q k a b)
    {l : s.K} (hp : 0 < l) (he : l^2 = k^2*(chosen low a b*(1-2*Pencil.center a b (mate low a b))))
    (hv : ∀ᶠ i in s.u, (v i).unit) (hl : ∀ᶠ i in s.u, 0 < ℓ i) (hH : ∀ᶠ i in s.u, 0 < H₀ i)
    (hm : Read s (fun i => scaledSize (r i) (ℓ i) (v i) (H₀ i) low) l)
    (hg : Read s (fun i => amp (v i)^2*(instrument r ℓ v i low).G) 1) :
    Read s (fun i => unitTime (f i) (instrument r ℓ v i low) low*normal (H₀ i) (ℓ i) (v i)) 1 := by
  have hs := (size_read hf e hp he).div (hm.mul hg) (by positivity)
  rw [mul_one,div_self hp.ne'] at hs
  obtain ⟨x,hx,hx',he'⟩ := hs.sqrt ((hs.positive one_pos).mono fun _ h => h.le)
  rw [(sq_eq_one_iff.mp he').resolve_right (ne_of_gt ((neg_lt_zero.mpr one_pos).trans_le hx'))] at hx
  exact hx.congr ((hv.and (hH.and hl)).mono fun i hi =>
    (norm_eq _ _ hi.1 hi.2.1 hi.2.2).symm)

end
end Tidal.Instant
