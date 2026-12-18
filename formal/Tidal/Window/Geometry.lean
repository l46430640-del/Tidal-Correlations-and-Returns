import Tidal.Instant.Estimate

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Span

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {a b k q y : R}

/-- The factor by which the angular odds grow between the two ties. -/
def sweepRatio (q : R) := (2+q)*(2*q-1)/((2-q)*(2*q+1))

def odds (k y : R) := (k+y)/(k-y)

theorem ratio_gt (h : 1 < q) (h' : q < 2) : 1 < sweepRatio q := by
  rw [sweepRatio,lt_div_iff₀ (mul_pos (sub_pos.mpr h') (by linarith))]
  nlinarith

theorem odds_pos (h : 0 < y) (h' : y < k) : 0 < odds k y :=
  div_pos (add_pos (h.trans h') h) (sub_pos.mpr h')

theorem at_tie (h : Pencil.Shape q k a b) {c d : R} (he : c+d = 1)
    (hd : 0 < 4-2*c) :
    odds k (Pencil.center a b c) = (1+2*k)/(1-2*k)*((2*k+d)/(2*k-d)) := by
  rw [odds,Pencil.center,eq_sub_of_add_eq' he]
  rw [← mul_div_mul_right _ _ hd.ne',add_mul,sub_mul,div_mul_cancel₀ _ hd.ne',
      show k*(4-2*c)+(1+4*a*b-c) = (1+2*k)*(2*k+(1-c)) from by
        linarith only [h.product],
      show k*(4-2*c)-(1+4*a*b-c) = (1-2*k)*(2*k-(1-c)) from by
        linarith only [h.product],div_mul_div_comm]

theorem factor (h : Pencil.Shape q k a b) :
    odds k (Pencil.center a b b)/odds k (Pencil.center a b a) = sweepRatio q := by
  rw [at_tie h ((add_comm b a).trans h.sum) h.sizes.2,at_tie h h.sum h.sizes.1,
    mul_div_mul_left _ _ (div_pos (by linarith only [h.radius]) h.small).ne']
  have ha : (2*k+a)/(2*k-a) = (2+q)/(2-q) := by
    rw [← mul_div_mul_right (2+q) _ h.radius.ne',add_mul,sub_mul,h.first]
  have hb : (2*k+b)/(2*k-b) = (2*q+1)/(2*q-1) := by
    rw [← mul_div_mul_right (2*q+1) _ h.positive.ne',add_mul,sub_mul,mul_assoc,
      mul_comm q b,h.second,one_mul]
  rw [ha,hb,div_eq_mul_inv ((2+q)/(2-q)),inv_div,div_mul_div_comm,sweepRatio]

variable {u w t : R}

theorem sector (h : Pencil.Shape q k a b) (he : q < 2) :
    1/5 < b ∧ 2/5 < k ∧ 7/10 < 2*Pencil.center a b a := by
  have hx := (div_lt_iff₀ h.positive).mp (h.ratio.trans_lt (h.half.mpr he))
  have hb : 1/5 < b := by linarith only [h.sum,hx]
  have hk : 2/5 < k := by
    have hp : 0 < 4/5-b := by linarith only [h.small,h.gaps.1]
    nlinarith only [h.radius,h.product,mul_pos (sub_pos.mpr hb) hp,
      congrArg (· * b) h.sum]
  refine ⟨hb,hk,?_⟩
  rw [Pencil.center,← mul_div_assoc,lt_div_iff₀ h.sizes.1]
  nlinarith only [h.product,h.sum,hb,hk]

/-- Slope of the log odds against the log of the inverse lifetime.
The two bounds hold also when the transverse axes interchange. -/
def Bounds (r : R) : Prop := 20 < 13*r ∧ 10*r < 49

theorem beam (hw : 4/5 < w) (hw' : w < 1) (hu : 1 < u) (hu' : u < 9/5)
    (ht : 7/10 < t) (ht' : t < w) (hd : 69*w < 49*u) :
    Bounds (2*w*((u+t)/(u^2-w^2))) := by
  have hv : 0 < u^2-w^2 := sub_pos.mpr ((sq_lt_sq₀ (by linarith) (by linarith)).mpr (hw'.trans hu))
  rw [Bounds,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hv,div_lt_iff₀ hv]
  have hp : 0 < w := by linarith
  constructor
  · linarith only [mul_pos (sub_pos.mpr hw) (show 0 < u+t by linarith),
      mul_pos (sub_pos.mpr hu') (show 0 < 20*u+76/5 by linarith),
      ht, sq_lt_sq₀ (by norm_num : (0:R) ≤ 4/5) hp.le |>.mpr hw]
  linarith only [mul_lt_mul_of_pos_left ht' hp,
    mul_pos (sub_pos.mpr hd) (show 0 < u+w by linarith)]

theorem fast (h : Pencil.Shape q k a b) (he : q < 2)
    (hy : Pencil.center a b a ≤ y) (hy' : y < k) (ht : t = a ∨ t = b) :
    Bounds (4*k*Instant.rate k y t) := by
  obtain ⟨hb,hk,hl⟩ := sector h he
  have hu : b ≤ t ∧ t ≤ a := by
    rcases ht with rfl|rfl <;> constructor <;> linarith only [h.gaps.1,h.gaps.2]
  have hp : 8*k^2 ≤ (1+b)^2 := by
    linarith only [sq_nonneg (1-3*b),congrArg (· * b) h.sum,h.product]
  have hd : 69*(2*k) < 49*(1+b) := by
    apply (sq_lt_sq₀ (by linarith only [hk]) (by linarith only [hb])).mp
    nlinarith only [hp,sq_pos_of_pos h.radius]
  have hh := beam (w := 2*k) (u := 1+t) (t := 2*y)
    (by linarith only [hk]) (by linarith only [h.small]) (by linarith only [hu.1,hb])
    (by linarith only [h.sum,hu.2,hb]) (by linarith only [hy,hl]) (by linarith only [hy'])
    (by linarith only [hd,hu.1])
  rw [show 2*(2*k) = 4*k by ring, show (2*k)^2 = 4*k^2 by ring] at hh
  exact hh

theorem slow (h : Pencil.Shape q k a b) (he : q < 2) (hu : 1 ≤ u) (hu' : u ≤ 2) :
    Bounds (4*k*u) := by
  constructor <;> nlinarith only [hu,hu',h.small,(sector h he).2.1]


def arcRate (k y v : R) := v/(k+y)+v/(k-y)

theorem angular {X : Core R} (m : X.Valid) {h z : R} (hu : h^2+z^2 = 1)
    (hp : 0 < X.y h) (hl : X.y h < X.k) :
    arcRate X.k (X.y h) (X.rising (X.P*z*z)) = 4*X.k*X.H := by
  have hf := m.sweep.radius_eq hu
  rw [ns_eq] at hf
  change X.y h^2+(X.P*z/(2*X.H))^2 = X.k^2 at hf
  have he : X.rising (X.P*z*z) = 2*X.H*(X.k^2-X.y h^2) := by
    have ht := m.pos
    rw [← hf,add_sub_cancel_left,Core.rising]
    field_simp
  have hm := sub_pos.mpr hl
  have ha := add_pos (hp.trans hl) hp
  rw [arcRate,he,sq_sub_sq]
  field_simp
  ring

theorem moving {X : Core R} {h n : R} (m : X.Valid)
    (ht : X.q < 2) (hy : X.first ≤ X.y h) (hl : X.y h ≤ X.last)
    (hn : n = X.H*X.α ∨ n = X.H*X.β) :
    Bounds (4*X.k*model n X.H X.P h) := by
  have e := m.sweep
  have he : 4*X.k^2*X.H^2 = X.P^2 := by
    rw [← e.equation,← e.product]
    ring
  have h₁ := hl.trans_lt (e.end_era ht)
  rcases hn with hn|hn
  · rw [Instant.reduce m.pos he (show n = X.H*(1-X.β) by rw [hn,← eq_sub_of_add_eq e.sum])]
    exact fast e.toShape ht hy h₁ (.inr rfl)
  rw [Instant.reduce m.pos he (show n = X.H*(1-X.α) by rw [hn,← eq_sub_of_add_eq' e.sum])]
  exact fast e.toShape ht hy h₁ (.inl rfl)

end Span

end
end Tidal.Letter
