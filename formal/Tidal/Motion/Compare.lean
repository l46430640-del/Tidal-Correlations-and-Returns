import Tidal.Motion.Flow

open Set Filter Topology Real
namespace Tidal.Motion
noncomputable section
open Tidal.Frame Particle Tidal.Vacuum Weaver
open scoped Classical ContDiff

open Axis
variable {g : Weaver.Metric} {p : Point} {v : Velocity}
  {r : ℝ} {d : Frame.Vector}

private theorem components (s : Cylinder g) (hp : 0 < p.1) (hv : v.unit)
    (he : ∀ i, eval g p d i = r*v.atAxis i) :
    d.o • vector g p v =
      ![d.o,d.x,d.y,d.b,r,r*acceleration (rates g p) v Axis.X/N g p,
        r*acceleration (rates g p) v Y/N g p,r*acceleration (rates g p) v B/N g p] := by
  have ho := he O
  have hx := he Axis.X
  have hy := he Y
  have hb := he B
  simp only [eval,Velocity.atAxis] at ho hx hy hb
  have hg := hv.1
  have hn := Npos g hp
  have ht := Bpos s hp
  have hu := Upos g p
  have hw := Vpos g hp
  have hg' : d.o * (N g p/v.G) = r := by
    rw [← mul_div_assoc,mul_comm,ho,mul_div_cancel_right₀ _ hg.ne']
  have hb' : d.o * (N g p/v.G*v.b/Bx g p) = d.b := by
    rw [← mul_div_assoc,← mul_assoc,hg',← hb,mul_comm,mul_div_cancel_right₀ _ ht.ne']
  have hy' : d.o * (N g p/v.G*v.y/V g p) = d.y+g.H p*d.b := by
    rw [← mul_div_assoc,← mul_assoc,hg',← hy,mul_comm,mul_div_cancel_right₀ _ hw.ne']
  have hx' : d.o * (N g p/v.G*v.x/U g p) = d.x+g.G p*d.b+g.A p*(d.y+g.H p*d.b) := by
    rw [← mul_div_assoc,← mul_assoc,hg',← hx,mul_comm,mul_div_cancel_right₀ _ hu.ne']
  have hf (a : ℝ) : d.o * (a/v.G) = r*a/N g p := by
    field_simp
    linear_combination a*ho
  funext i
  fin_cases i <;> simp [vector,hg',hb',hf]
  · rw [mul_sub,mul_sub,hx',mul_left_comm d.o (g.A p),hy',mul_left_comm d.o (g.G p),hb']
    ring
  rw [mul_sub,hy',mul_left_comm d.o (g.H p),hb']
  ring

def line (T ξ η θ τ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  encode (T t) (ξ t) (η t) (θ t) (τ t-τ 0) (u t)

variable {T ξ η θ τ : ℝ → ℝ} {u : ℝ → Velocity}

theorem along (s : Cylinder g) (h : Fall g T ξ η θ τ u) :
    Along (field g) T (line T ξ η θ τ u) := by
  intro t ht
  obtain ⟨hv,d,r,_,hd,hT,hx,hy,hθ,hτ,he,hv'⟩ := h _ ht
  refine ⟨d.o,hd,hT,?_⟩
  unfold field line
  erw [decode hv,components s (radius_pos _) hv he]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hT
  · exact hx
  · exact hy
  · exact hθ
  · exact hτ.sub_const _
  · exact hv' Axis.X
  · exact hv' Y
  · exact hv' B

/-- Free fall from the same point and velocity agrees at the same
area, including both lifted orbit coordinates and elapsed proper time. -/
theorem unique {S x y z σ : ℝ → ℝ} {w : ℝ → Velocity} {a b : ℝ}
    (s : Cylinder g) (h : Fall g T ξ η θ τ u) (k : Fall g S x y z σ w)
    (hT : T 0 = S 0) (hx : ξ 0 = x 0) (hy : η 0 = y 0)
    (hz : θ 0 = z 0) (hv : u 0 = w 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : T a = S b) :
    ξ a = x b ∧ η a = y b ∧ θ a = z b ∧ τ a-τ 0 = σ b-σ 0 ∧ u a = w b := by
  have eq := Along.unique (smooth s) (along s h) (along s k)
    (by simp [line,hT,hx,hy,hz,hv]) hT ha hb he
  refine ⟨congrFun eq 1,congrFun eq 2,congrFun eq 3,congrFun eq 4,?_⟩
  have hu := congrArg speed eq
  unfold line at hu
  rw [decode (h a ha).1,decode (k b hb).1] at hu
  exact hu

end
end Tidal.Motion
