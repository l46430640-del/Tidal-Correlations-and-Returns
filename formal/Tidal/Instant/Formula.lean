import Tidal.Optics.Choice
import Tidal.Location.Moduli

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! All inputs of this clock are obtained from the rest-frame
Weyl matrix at a single crossing. The lower extreme is
used at a passage, the upper extreme at an era crossing. -/

def U (M : Mat) := Ranks.rank (Ranks.decode (special M).re)
def shape (M : Mat) (low : Bool := false) : ℝ :=
  if low then Spectral.recover (special M) else (2:ℝ)^U M
def κ (q : ℝ) := q/(1+q^2)
def α (q : ℝ) := q*κ q
def β (q : ℝ) := κ q/q
def position (q : ℝ) (low : Bool := false) :=
  let a := mate low (α q) (β q)
  (1+4*κ q^2-a)/(4-2*a)
def ν (q : ℝ) (d : Optics.Data) (low : Bool := false) :=
  if dark d then mate low (α q) (β q) else chosen low (α q) (β q)
def size (q : ℝ) (low : Bool := false) :=
  κ q * √(chosen low (α q) (β q)*(1-2*position q low))
def unitTime (q : ℝ) (d : Optics.Data) (low : Bool := false) :=
  √(size q low/(d.magnitude*d.G))
def rate {R : Type} [Field R] (k y t : R) := (1+t+2*y)/((1+t)^2-4*k^2)

def prediction (M : Mat) (low : Bool := false) :=
  let q := shape M low
  let d := result M low
  unitTime q d low * rate (κ q) (position q low) (ν q d low)
theorem shape_eq {r : Polar} {ℓ : ℝ} {v : Velocity} (hv : v.unit)
    (hr : r.valid) (hl : 0 < ℓ) (he : finish r) :
    shape (Boost.rest r ℓ v) = 1+Ranks.decode (S r).re := by
  have hh := (Ranks.decoded he.2).1.1
  have h2 := (log_pos one_lt_two).ne'
  rw [shape,if_neg (by decide : ¬false = true),U,Boost.index hv hr hl,Ranks.rank,rpow_def_of_pos two_pos,
    mul_div_cancel₀ _ h2,exp_log (by positivity)]

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {q k a b : R}

theorem recompute (h : Pencil.Shape q k a b) : q/(1+q^2) = k := by
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -q*h.sum + q*h.first + h.second

theorem gap (h : Pencil.Shape q k a b) {t : R} (ht : 0 < t) :
    0 < (1+t)^2-4*k^2 := by
  have hs := h.small
  have hr := h.radius
  nlinarith

theorem rate_pos (h : Pencil.Shape q k a b) {t : R} (ht : 0 < t) (low : Bool) :
    0 < rate k (Pencil.center a b (mate low a b)) t := by
  have he := h.centers
  have hp : 0 < Pencil.center a b (mate low a b) := by
    cases low
    · exact he.1.trans he.2.2
    exact he.1
  exact div_pos (by positivity) (gap h ht)
variable {ι : Type} {s : Scale ι} {f : ι → ℝ}
  {x y a₀ b₀ : s.K}

theorem recalculate (hf : Read s f x) (e : Pencil.Shape x y a₀ b₀) (low : Bool) :
    Read s (fun i => κ (f i)) y ∧
    Read s (fun i => chosen low (α (f i)) (β (f i))) (chosen low a₀ b₀) ∧
    Read s (fun i => mate low (α (f i)) (β (f i))) (mate low a₀ b₀) ∧
    Read s (fun i => position (f i) low) (Pencil.center a₀ b₀ (mate low a₀ b₀)) := by
  have hk := hf.div ((Read.one s).add (hf.pow 2)) (by positivity)
  rw [recompute e] at hk
  have hx := zero_lt_one.trans e.ordered
  have ha := hf.mul hk
  have hb := hk.div hf hx.ne'
  rw [← e.first] at ha
  rw [← (eq_div_iff hx.ne').mpr e.second] at hb
  have h : Read s (fun i => mate low (α (f i)) (β (f i))) (mate low a₀ b₀) := by
    cases low
    · exact hb
    exact ha
  refine ⟨hk,?_,h,?_⟩
  · cases low
    · exact ha
    exact hb
  rw [Pencil.center,mul_assoc (4:s.K) a₀ b₀,e.product]
  exact (((Read.one s).add ((Read.four s).mul (hk.pow 2))).sub h).div
    ((Read.four s).sub ((Read.two s).mul h)) (by
      cases low
      · exact e.sizes.2.ne'
      exact e.sizes.1.ne')
end
end Tidal.Instant
