import Tidal.Dial.Moments

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

variable {ι : Type} {s : Scale ι} {M : ι → Mat} {u : ι → Polar}
  {v : ι → Velocity} {ℓ D : ι → ℝ} {n H P h z r k a b σ : s.K}

theorem calibrate (e : Sweep H P r k a b) (m : Sample s u n H 0 P h z)
    (hb : Optics.Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hD : Read s D H) (hz : z ≠ 0)
    (hm : ∀ {X}, MRead s (fun i => A (u i)) X → MRead s M X)
    (hu : ns (side H P h z b) ≤ ns (leading H P h z a b))
    (hw : ns (leading H P h z a b) ≤ ns (side H P h z a)) :
    let N := report (fun i => factor (u i) (ℓ i)) v M
    0 < Instant.model n H P h ∧
    Read s (fun i => q (N i)) r ∧
    Read s (fun i => clock (N i)*Instant.normal (D i) (ℓ i) (v i)) (Instant.model n H P h) ∧
    ∀ᶠ i in s.u, fast (N i) := by
  let x := leading H P h z a b
  let y := side H P h z b
  let w := side H P h z a
  let L := Precision.common H P h z
  let j := leg H P h z a b
  have h₀ : ns y = L*b := Precision.leg e m.unit_sq (.inr rfl)
  have h₁ : ns w = L*a := Precision.leg e m.unit_sq (.inl rfl)
  have hp : 0 < L := Precision.common_pos e m.unit_sq
  have h₂ : ns x = L*j := by rw [mul_comm]; exact (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨hs,hn,hh⟩ := positions m e hz (c := a) (d := b) (.inl ⟨rfl,rfl⟩)
  obtain ⟨t,Y,W,ht,hnt,hp',hX,hY,hW,hn'⟩ :
      ∃ (t : s.K) (Y W : Z s.K), 0 < t ∧ n = H*(1-t) ∧
        (Y = y ∧ W = w ∨ Y = w ∧ W = y) ∧ MRead s M (diag x Y W) ∧
        ns Y = L*t ∧ ns W = L*(1-t) ∧ x ≠ Y := by
    rcases hn with hn|hn
    · refine ⟨b,y,w,e.positive,?_,.inl ⟨rfl,rfl⟩,hm (axes m e hn hh),h₀,?_,hs.xy⟩
      · rw [← eq_sub_of_add_eq hh,hn]
      rw [h₁,← eq_sub_of_add_eq hh]
    have h' := (add_comm ..).trans hh
    refine ⟨a,w,y,e.radius.trans e.gaps.2,?_,.inr ⟨rfl,rfl⟩,hm (axes m e hn h'),h₁,?_,hs.xz⟩
    · rw [← eq_sub_of_add_eq h',hn]
    rw [h₀,← eq_sub_of_add_eq h']
  have he : x = -(Y+W) := by
    rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    rw [add_comm]
    rfl
  have hc : ∀ᶠ i in s.u, factor (u i) (ℓ i) ≠ 0 :=
    (m.valid.and hl).mono fun _ h' => factor_ne h'.1 h'.2
  obtain ⟨hq,hj,hk,hν,hf⟩ := extract e.toShape hp hb hc hX rfl hp' h₀ h₁ h₂ hW hn' hu hw
  have hh' : 4*k^2*H^2 = P^2 := by rw [← e.equation,← e.product]; ring
  have hH := e.pos
  rw [Instant.reduce hH hh' hnt]
  refine ⟨rate_pos e m.unit_sq ht,hq,?_,hf⟩
  have hd : 4*ns (x-Y)/(16*H^4) = intensityAt k (point H P h z).re j t := by
    rw [separation he h₂ hY hW]
    unfold L intensityAt
    rw [size e]
    field_simp
  have hx : 0 < intensityAt k (point H P h z).re j t := by
    rw [← hd]
    exact div_pos (mul_pos (by norm_num) (ns_pos.mpr (sub_ne_zero.mpr hn'))) (by positivity)
  obtain ⟨hc',hy⟩ := center e m.unit_sq hw
  apply run e.toShape ht hc' hy hk hj hν hx
  · filter_upwards [hl,hD.positive hH,hb.timelike] with i h' h'' hv
    exact div_pos (mul_pos hv.1 h'') h'
  have hi := (powers hb hX he).1.div ((Read.ofNat s 16).mul (hD.pow 4)) (by positivity)
  rw [hd] at hi
  apply hi.congr
  filter_upwards [m.valid,hl,hD.positive hH,hb.timelike] with i hr h' h'' hv using
    (intensity hv hr h' h'' (M i)).symm

end
end Tidal.Dial
