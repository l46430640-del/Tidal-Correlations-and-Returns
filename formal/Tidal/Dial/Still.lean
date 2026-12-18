import Tidal.Dial.Noise
import Tidal.Rest.Reading

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

/-! In the slow limit the squared norm is just the sum of the three
squared radii. Comparing with twice the extreme sum separates both
branches without measuring projectors. -/

def length (N : Mat) := √(√(radius N*(1-2*position N)/total N))
def tilt (N : Mat) := position N / Instant.κ (q N)
def time (N : Mat) :=
  if fast N then clock N else length N * Rest.integral (Instant.κ (q N)) (tilt N)

variable {ι : Type} {s : Scale ι} {M N : ι → Mat}
  {u : ι → Polar} {ℓ D : ι → ℝ} {n H P h z r k a b : s.K}
  {x Y W : Z s.K}

theorem diagonal (m : MRead s M (diag x Y W)) :
    Read s (fun i => power (M i)) (ns x + ns Y + ns W) := by
  simpa [Optics.total,diag,Fin.sum_univ_succ,add_assoc] using m.power

theorem scaled {d : ℂ} (hd : d ≠ 0) (M : Mat) :
    q (d • M) = q M ∧ fraction (d • M) = fraction M ∧
    radius (d • M) = radius M ∧ (fast (d • M) ↔ fast M) := by
  have h0 := norm_pos_iff.mpr hd
  have hp : 0 < ‖d‖^2 := by positivity
  obtain ⟨hs,hl,hm⟩ := scale d M
  rw [q,fraction,radius,fast,total_eq,hs,hl,hm,Precision.power_smul,mul_left_comm (2:ℝ),
    mul_le_mul_iff_right₀ hp,mul_div_mul_left _ _ hp.ne',mul_div_mul_left _ _ hp.ne',
    mul_mul_mul_comm (‖d‖^2),← sq,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hp.ne')]
  exact ⟨rfl,rfl,rfl,Iff.rfl⟩

theorem still (e : Sweep H P r k a b) (m : Sample s u n H 0 P h z)
    (hl : ∀ᶠ i in s.u, 0 < ℓ i) (hD : Read s D H) (hz : z ≠ 0)
    (hm : ∀ {X}, MRead s (fun i => A (u i)) X → MRead s M X)
    (hN : ∀ᶠ i in s.u, N i = factor (u i) (ℓ i) • M i)
    (hu : ns (side H P h z b) ≤ ns (leading H P h z a b))
    (hw : ns (leading H P h z a b) ≤ ns (side H P h z a)) :
    (∀ᶠ i in s.u, ¬fast (N i)) ∧
    Read s (fun i => q (N i)) r ∧
    Read s (fun i => position (N i)) (point H P h z).re ∧
    Read s (fun i => length (N i)*(D i/ℓ i)) 1 := by
  let x := leading H P h z a b
  let y := side H P h z b
  let w := side H P h z a
  let L := Precision.common H P h z
  let j := leg H P h z a b
  have h₀ : ns y = L*b := Precision.leg e m.unit_sq (.inr rfl)
  have h₁ : ns w = L*a := Precision.leg e m.unit_sq (.inl rfl)
  have hp : 0 < L := Precision.common_pos e m.unit_sq
  have h₂ : ns x = L*j := by rw [mul_comm]; exact (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨_,hn,hh⟩ := positions m e hz (c := a) (d := b) (.inl ⟨rfl,rfl⟩)
  obtain ⟨Y,W,hp',hX⟩ :
      ∃ Y W, (Y = y ∧ W = w ∨ Y = w ∧ W = y) ∧ MRead s M (diag x Y W) := by
    rcases hn with hn|hn
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,hm (axes m e hn hh)⟩
    exact ⟨_,_,.inr ⟨rfl,rfl⟩,hm (axes m e hn ((add_comm ..).trans hh))⟩
  obtain ⟨ht,hq,hj,hk⟩ := recover e.toShape hp hX rfl hp' h₀ h₁ h₂ hu hw
  have hs := diagonal hX
  have hh' : ns Y + ns W = L := by
    rw [show ns Y + ns W = ns w + ns y by
      rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact add_comm ..
      rfl,h₁,h₀,← mul_add,hh,mul_one]
  rw [add_assoc,hh'] at hs
  have hx : ns x + L < 2*L := by
    have h' : ns x < L := hw.trans_lt (h₁.trans_lt (mul_lt_of_lt_one_right hp ((lt_add_of_pos_right a e.positive).trans_eq hh)))
    rw [two_mul]; exact add_lt_add_left h' _
  have hs' := hs.lt ((Read.two s).mul ht) hx
  have hc := (m.valid.and hl).mono fun i hi => factor_ne hi.1 hi.2
  have he := (hc.and hN).mono fun i hi => by simpa only [← hi.2] using scaled hi.1 (M i)
  have ha := hk.congr (he.mono fun i hi => hi.2.2.1.symm)
  obtain ⟨hf,hg⟩ := center e m.unit_sq hw
  have hy := infer hf hg ha (hj.congr (he.mono fun i hi => hi.2.1.symm))
  refine ⟨(hs'.and he).mono (fun _ hi => mt hi.2.2.2.2.mp hi.1.not_ge),
    hq.congr (he.mono fun _ hi => hi.1.symm),hy,?_⟩
  have hd := hD.positive e.pos
  have hi := ht.div ((Read.ofNat s 16).mul (hD.pow 4)) (by have := e.pos; positivity)
  have h0 : L/(16*H^4) = k^2*(1-2*(point H P h z).re) := by
    unfold L
    rw [size e]
    have := e.pos
    field_simp
  have h1 := div_pos hp (show (0:s.K) < 16*H^4 by have := e.pos; positivity)
  rw [h0] at h1 hi
  apply synchronize (v := fun i => total (N i))
    (ha.mul ((Read.one s).sub ((Read.two s).mul hy))) h1
    ((hd.and hl).mono fun _ hi => div_pos hi.1 hi.2)
  refine hi.congr ?_
  filter_upwards [hl,hd,m.valid,hN] with i hℓ hh hv hn'
  rw [hn',total_eq,factor_norm hv]
  field_simp
  ring

end
end Tidal.Dial
