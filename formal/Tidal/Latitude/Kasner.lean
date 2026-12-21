import Tidal.Latitude.Decode

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def advance (x : R) := max (x-1) (1/(x-1))

theorem subtract {x : R} (hx : 2 ≤ x) : advance x = x-1 := by
  have hh : 1 ≤ x-1 := by linarith
  exact max_eq_left (((div_le_one (zero_lt_one.trans_le hh)).mpr hh).trans hh)

theorem reciprocal {x : R} (hx : 1 < x) (hy : x ≤ 2) : advance x = 1/(x-1) := by
  have hh : x-1 ≤ 1 := by linarith
  exact max_eq_right (hh.trans ((one_le_div (sub_pos.mpr hx)).mpr hh))

theorem step {r : ℕ → ℝ} (h : Shadow.Regular r) (i : ℕ) :
    advance (q r i) = q r (i+1) := by
  have hl := h.exactPhase (i+1)
  have hv : 1 < q r (i+1) := (one_lt_div hl.1).mpr hl.2
  rw [h.reciprocal]
  split
  · rw [subtract (by linarith),add_sub_cancel_left]
  rw [reciprocal (by linarith [hl.1]) (by linarith [hl.2]),add_sub_cancel_left]
  rfl

theorem q_high {r : ℕ → ℝ} (h : Shadow.Regular r) (i : ℕ) : 1 < q r i :=
  (one_lt_div (h.exactPhase i).1).mpr (h.exactPhase i).2

theorem no_integer {r : ℕ → ℝ} (h : Shadow.Regular r) (i n : ℕ) :
    q r i ≠ n := by
  rw [h.strip]
  have hz := h.exactPhase (h.next i)
  intro he
  have ha : h.last i+1 < n := by exact_mod_cast (show (↑(h.last i+1):ℝ) < n by linarith [hz.1])
  have hb : n < h.last i+1+1 := by exact_mod_cast (show (n:ℝ) < ↑(h.last i+1)+1 by linarith [hz.2])
  omega

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}

theorem read_max (hf : Read s f x) (hg : Read s g y) :
    Read s (fun i => max (f i) (g i)) (max x y) := by
  rcases s.u.em (fun i => f i ≤ g i) with h|h
  · rw [max_eq_right (hf.le hg h)]
    exact hg.congr (h.mono fun _ hi => (max_eq_right hi).symm)
  have he := h.mono fun _ hi => (lt_of_not_ge hi).le
  rw [max_eq_left (hg.le hf he)]
  exact hf.congr (he.mono fun _ hi => (max_eq_left hi).symm)

theorem read_step (hf : Read s f x) (hx : 1 < x) :
    Read s (fun i => advance (f i)) (advance x) := by
  have hg := hf.sub (Read.one s)
  exact read_max hg ((Read.one s).div hg (sub_pos.mpr hx).ne')

variable {A : ι → Train} {J : ι → ℕ} {m : Core s.K}

theorem read_next (e : Epoch s A J C) (p : Anchor s A J m) :
    Read s (fun i => q (A i).r (J i+1)) (advance m.q) :=
  (read_step (p.shadow e) p.sweep.ordered).congr
    (e.control.mono fun _ hi => step hi.late.regular _)

theorem later_epoch (e : Epoch s A J C) (n : ℕ) :
    Epoch s A (fun i => J i+n) C := by
  induction n with
  | zero => exact e
  | succ _ ih => exact ih.next

end
end Tidal.Latitude
