import Tidal.Tiling.Length
import Tidal.Tiling.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}
open Landing Takeoff Realize LocalWave
variable {κ ν c t q θ B C ε : ℝ} {o : Turn.Orbit} {m k : ℕ}
  {J : Set ℝ} {p : Piece} {W : Fin N → Wave} {f : Fin N → Piece}

theorem offset (o : Turn.Orbit) (ν c t θ x : ℝ) :
    (base o ν c t θ).move x = base o ν c t (θ+ν*x) := by
  refine Piece.ext fun y => ?_
  have he : θ+ν*(y+x) = θ+ν*x+ν*y := by ring
  exact ⟨fun j => by cases j <;> simp [Piece.move,base,original,circle,he],rfl,by
    simp only [Piece.move,base,he]⟩

theorem periodic (hp : ν*P = 2*π) (o : Turn.Orbit) (c t θ : ℝ) :
    (base o ν c t θ).move P = base o ν c t θ := by
  rw [offset,hp]
  refine Piece.ext fun y => ?_
  have he : θ+2*π+ν*y = θ+ν*y+2*π := by ring
  exact ⟨fun j => by cases j <;> simp [base,original,circle,Frame.tilt,Frame.cone,he],rfl,by
    simp [base,potential,he]⟩

theorem center_move (hp : ν*P = 2*π) (o : Turn.Orbit) (c t θ a w : ℝ) (i : Fin N × ℤ) :
    (base o ν c t θ).move (centers a w P i) =
      base o ν c t (θ+ν*site a w i.1) := by
  unfold centers
  rw [← zsmul_eq_mul,((Piece.loop (periodic hp o c t θ)).zsmul i.2) _,offset]

def pattern (a w P : ℝ) (f : Fin N → Piece) (p : Piece) :=
  install w (centers (N := N) a w P) (fun i => f i.1) p

theorem Mesh.loop (h : Mesh a b w N) (hp : b-a ≤ P) (hr : p.move P = p) (f : Fin N → Piece) :
    (pattern a w P f p).move P = pattern a w P f p :=
  (h.periodic hp).loop hr (next N) (step _ _ _) (fun _ => rfl)

theorem Mesh.bounds (h : Mesh a b w N) {i : Fin N × ℤ}
    (hx : inside w (centers a w P) x i) : x - i.2*P ∈ Ioo a b := by
  rw [inside,centers,abs_lt] at hx
  constructor <;> linarith [h.margin i.1]

def confined (a b P : ℝ) (p d : Piece) :=
  ∀ x, (∀ l : ℤ, x - l*P ∉ Ioo a b) → p.Germ d x

structure Pattern (o : Turn.Orbit) (κ ν c t θ a b P w δ B r C ε : ℝ) (m : ℕ) (q : ℝ)
    (J : Set ℝ) (W : Fin N → Wave) (f : Fin N → Piece) : Prop where
  mesh : Mesh a b w N
  period : ν*P = 2*π
  fits : b-a ≤ P
  late : o.a ≤ t
  cost : 0 ≤ B
  fraction : 0 < δ
  at_site : ∀ i, placed o κ ν c m q J t (θ+ν*site a w i) r C ε w δ B (W i) (f i)

namespace Pattern
variable (h : Pattern o κ ν c t θ a b P w δ B r C ε m q J W f)
include h

theorem fitted :
    Fitted (Landing.clock o κ t) w δ B (m-1) (centers a w P)
      (fun i : Fin N × ℤ => trace (W i.1) (Landing.clock o κ t))
      (base o ν c t θ) (fun i => f i.1) := by
  have hv : ν ≠ 0 := left_ne_zero_of_mul (by rw [h.period]; exact two_pi_pos.ne' : ν*P ≠ 0)
  refine ⟨h.mesh.periodic h.fits,base_valid h.late hv _ _,h.cost,h.fraction,fun i => ?_⟩
  rw [center_move h.period]
  exact (h.at_site i.1).2.2

theorem outside :
    confined a b P (pattern a w P f (base o ν c t θ)) (base o ν c t θ) := by
  intro x hx
  refine h.fitted.outside ?_
  rintro ⟨i,hi⟩
  exact hx i.2 (h.mesh.bounds hi)

end Pattern

end
end Tidal.Tiling
