import Tidal.Matrix.Cross

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! The speciality index off the central sweep. Both invariants
are real after rescaling, even during a twist transition. -/

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def kasner (r : R) := 27*r^2*(1-r)^2/(4*(1-r+r^2)^3)

theorem range_kasner {r : R} (hp : 0 < r) (hr : r < 1) (hx : 2*r ≠ 1) :
    0 < kasner r ∧ kasner r < 1 := by
  have hd := sub_pos.mpr hr
  have hq : 0 < 1-r+r^2 := by positivity
  refine ⟨by unfold kasner; positivity,?_⟩
  rw [kasner,div_lt_one (by positivity)]
  have h := mul_pos (mul_pos (sq_pos_of_pos (by linarith : 0 < 1+r))
    (sq_pos_of_pos (by linarith : 0 < 2-r))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm))
  linarith only [h]

theorem kasner_value {r A B g V : R} (hp : 0 < B) (hr : 0 < r) (ht : r < 1)
    (he : 2*A*r = B*(1+r^2)) (hg : g = 2*A-B) (hv : V = 2*(A-B)*B^2) :
    0 < g ∧ 0 < V ∧ 27*V/(4*g^3) = kasner r := by
  have h1 : A = B*(1+r^2)/(2*r) := by rw [eq_div_iff (by positivity)]; linarith
  have h2 := sub_pos.mpr ht
  have h3 : g = B*(1-r+r^2)/r := by rw [hg,h1]; field_simp; ring
  have h4 : V = B^3*(1-r)^2/r := by rw [hv,h1]; field_simp; ring
  rw [h3,h4,kasner]
  refine ⟨by positivity,by positivity,?_⟩
  field_simp

theorem outer_index {g V t : R} (hg : 0 < g) (hv : 0 < V)
    (ht : t = 1 ∨ t = -1) :
    index (cx (g*V)) (cx (-t*V^2)) = cx (27*V/(4*g^3)) := by
  unfold index
  rw [← map_ofNat cx 27,← map_ofNat cx 4,← map_pow,← map_pow,← map_mul,← map_mul,← map_div₀]
  congr 1
  rcases ht with rfl|rfl <;> field_simp
end

variable {ι : Type} {s : Scale ι} {f : ι → Polar} {n H D P L t : s.K}

structure Far {ι : Type} (s : Scale ι) (f : ι → Polar) (n H D P L t : s.K) : Prop where
  valid : ∀ᶠ i in s.u, (f i).valid
  rn : Read s (fun i => (f i).n) n
  rH : Read s (fun i => (f i).H) H
  rD : Read s (fun i => (f i).D) D
  rP : Read s (fun i => (f i).P) P
  rJ : Read s (fun i => (f i).J) L
  rC : Read s (fun i => (f i).C) (t*L)
  rh : Read s (fun i => (f i).h) t
  rz : Read s (fun i => (f i).ζ) 0

namespace Far
variable (m : Far s f n H D P L t)
include m

theorem sign : t = 1 ∨ t = -1 := by
  have he := ((m.rh.pow 2).add (m.rz.pow 2)).eq (Read.one _) (m.valid.mono fun _ hi => hi.2.2)
  exact sq_eq_one_iff.mp (by simpa using he)

theorem polynomial :
    let V := transported H (t*P) L n
    CRead s (fun i => quad (data (f i))) (cx ((2*H-t*P)*V)) ∧
    CRead s (fun i => cubic (data (f i))) (cx (-t*V^2)) := by
  have h1 := (((Read.four s).mul m.rn).mul (m.rH.sub m.rn)).eq
    (((m.rP.pow 2).add (m.rJ.pow 2)).add (m.rD.pow 2))
    (m.valid.mono fun _ hi => hi.2.1)
  have he : 4*cx n*(cx H-cx n) = cx P^2+cx L^2+cx D^2 := by
    simpa only [map_mul,map_pow,map_sub,map_add,map_ofNat] using congrArg cx h1
  have ht : cx t = 1 ∨ cx t = -1 := by rcases m.sign with h|h <;> simp [h]
  have hm : Match (CRead s) (fun i => data (f i))
      ⟨cx n,cx H,cx D,cx P,cx L,cx t*cx L,cx t⟩ :=
    ⟨m.rn.cast,m.rH.cast,m.rD.cast,m.rP.cast,m.rJ.cast,by rw [← map_mul]; exact m.rC.cast,
      ⟨m.rh,m.rz⟩⟩
  have hr := (complex_rules s).both hm
  obtain ⟨hi,hj⟩ := outer he ht
  rw [hi,hj] at hr
  simpa only [transported,map_mul,map_pow,map_neg,map_sub,map_add,map_ofNat] using hr

theorem speciality {r A B : s.K} (hp : 0 < B) (hr : 0 < r) (ht : r < 1) (hx : 2*r ≠ 1)
    (he : 2*A*r = B*(1+r^2)) (hg : 2*H-t*P = 2*A-B)
    (hv : transported H (t*P) L n = 2*(A-B)*B^2) :
    CRead s (fun i => S (f i)) (cx (kasner r)) ∧
      ∀ᶠ i in s.u, quad (data (f i)) ≠ 0 ∧ 0 < (S (f i)).re ∧ (S (f i)).re < 1 := by
  obtain ⟨ha,hb,hh⟩ := kasner_value hp hr ht he hg hv
  obtain ⟨hi,hj⟩ := m.polynomial
  have hn := (map_ne_zero cx).mpr (mul_pos ha hb).ne'
  have hs := read_index hi hj hn
  rw [outer_index ha hb m.sign,hh] at hs
  obtain ⟨hl,hu⟩ := range_kasner hr ht hx
  exact ⟨hs,(hi.nonzero hn).and ((hs.re.positive hl).and (hs.re.lt (Read.one s) hu))⟩
end Far

end
end Tidal.Tides
