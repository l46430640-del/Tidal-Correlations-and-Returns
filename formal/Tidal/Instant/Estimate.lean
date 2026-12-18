import Tidal.Instant.Scale

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! The local expression in terms of the expansion axes.
The star supplies the longitudinal exponent without identifying
a spatial frame or taking numerical differences of large tides. -/

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ H₀ : ι → ℝ} {f : ι → ℝ}

def model {R : Type} [Field R] (n H P h : R) :=
  H*(2*H-n+P*h)/((2*H-n)^2-P^2)

theorem reduce {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n H P h k t : R} (hH : 0 < H) (he : 4*k^2*H^2 = P^2)
    (hn : n = H*(1-t)) :
    model n H P h = rate k (P*h/(2*H)) t := by
  have hd : (2*H-n)^2-P^2 = H^2*((1+t)^2-4*k^2) := by
    rw [hn,← he]; ring
  have hu : H*(2*H-n+P*h) = H^2*(1+t+2*(P*h/(2*H))) := by
    rw [hn]
    field_simp
    ring
  rw [model,hd,hu,mul_div_mul_left _ _ (pow_ne_zero _ hH.ne'),rate]

theorem local_scale (low : Bool) (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hz : z ≠ 0) (he : (point H P h z).re = Pencil.center a b (mate low a b))
    (hq : Read s (fun i => shape (screen r ℓ v i) low) q) (hH : Read s H₀ H) :
    (∀ᶠ i in s.u, finite (screen r ℓ v i) low) ∧
    Read s (fun i => 1/(instrument r ℓ v i low).G) 0 ∧ 0 < model n H P h ∧
    Read s (fun i => prediction (screen r ℓ v i) low*normal (H₀ i) (ℓ i) (v i)) (model n H P h) := by
  obtain ⟨f,g,u,hs,hf,hg,hu⟩ := selectStar m e hz low he
  have hc := options low a b
  obtain ⟨l,hp,hm,he'⟩ := magnitude m e p.timelike hl hs (hc.imp And.left And.left) hu hH
  rw [he] at he'
  obtain ⟨hG,hb⟩ := branch m e p hl hs hz hc hf hg hu
  have hs₀ := restore hq e.toShape hp he' p.timelike hl (hH.positive e.pos) hm hG
  obtain ⟨hk,hα,hβ,hy⟩ := recalculate hq e.toShape low
  have hν : ∃ t > 0, n = H*(1-t) ∧
      Read s (fun i => ν (shape (screen r ℓ v i) low) (instrument r ℓ v i low) low) t := by
    have hs : chosen low a b + mate low a b = 1 := (positions m e hz hc).2.2
    have hp := e.radius.trans e.gaps.2
    rcases hb with ⟨hn,hd⟩|⟨hn,hd⟩
    · refine ⟨mate low a b,by cases low; exact e.positive; exact hp,?_,hβ.congr (hd.mono fun i hi => (if_pos hi).symm)⟩
      rw [← eq_sub_of_add_eq hs,hn]
    refine ⟨chosen low a b,by cases low; exact hp; exact e.positive,?_,hα.congr (hd.mono fun i hi => (if_neg hi).symm)⟩
    rw [← eq_sub_of_add_eq ((add_comm ..).trans hs),hn]
  obtain ⟨t,ht,hn,hr⟩ := hν
  have hx : 4*k^2*H^2 = P^2 := by
    rw [← e.product,← e.equation]
    ring
  have hmd : model n H P h = rate k (Pencil.center a b (mate low a b)) t :=
    (reduce e.pos hx hn).trans (congrArg (fun y => rate k y t) he)
  refine ⟨?_,?_,hmd.symm ▸ rate_pos e.toShape ht low,?_⟩
  · filter_upwards [hs,m.valid,hl,p.timelike] with i hi hv hℓ h₁ using
      ⟨_,_,_,arrive hi hv hℓ h₁⟩
  · have hi := (p.inverse.pow 2).div hG one_ne_zero
    norm_num at hi
    refine hi.congr ?_
    filter_upwards [p.timelike] with i hv
    have ha : Optics.amp (v i) ≠ 0 := div_ne_zero one_ne_zero hv.1.ne'
    rw [← div_div,div_self (pow_ne_zero _ ha)]
  have h₁ := (Read.one s).add hr
  have h₂ := (h₁.add ((Read.two s).mul hy)).div
    ((h₁.pow 2).sub ((Read.four s).mul (hk.pow 2))) (gap e.toShape ht).ne'
  have h₃ := hs₀.mul h₂
  rw [hmd]
  rw [one_mul] at h₃
  refine h₃.congr (.of_forall fun i => ?_)
  simp only [prediction,rate,instrument]
  ring

end
end Tidal.Instant
