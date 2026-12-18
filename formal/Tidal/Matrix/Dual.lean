import Tidal.Matrix.Models
import Tidal.Matrix.Measure

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! The two scalar invariants of the central model, with their
derivatives. The twist pair may be moving at full speed. -/

@[local simp] theorem dre {F : Type} [CommRing F] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : D₁ F).re = ofNat(n) := rfl

@[local simp] theorem dimag {F : Type} [CommRing F] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : D₁ F).im = 0 := rfl

abbrev cst {F : Type} [CommRing F] := algebraMap F (D₁ F)

def path {F : Type} [Field F] (n H D P t u : F) : Input (D₁ F) :=
  ⟨⟨n,-D^2/2⟩,cst H,⟨D,D*(2*n-H)⟩,cst P,0,0,⟨t,u⟩⟩

theorem central_path {F : Type} [Field F] [CharZero F] {n H D P a b : F}
    (he : 4*n*(H-n) = P^2+D^2) (hs : a+b = 1) (hp : 4*H^2*a*b = P^2) (t u : F) :
    let r := path n H D P t u
    let v := P^2*t-2*H*P*b
    let w := P^2*t-2*H*P*a
    let p := P^2*u
    quad r = ⟨pair v w,dpair v w p p⟩ ∧ cubic r = ⟨Pencil.prod v w,dprod v w p p⟩ := by
  let N : D₁ F := ⟨n,-D^2/2⟩
  let A : D₁ F := ⟨D,D*(2*n-H)⟩
  have he' : 4*N*(cst H-N) = (cst P)^2+A^2 := by
    apply QuadraticAlgebra.ext <;> simp [cst,pow_two,A,N]
    · simpa only [pow_two] using he
    ring
  have hs' : cst a+cst b = 1 := by rw [← map_add,hs,map_one]
  have hp' : 4*(cst H)^2*cst a*cst b = (cst P)^2 := by
    simpa only [map_mul,map_ofNat,map_pow] using congrArg cst hp
  have h := central he' hs' hp' ⟨t,u⟩
  let v := P^2*t-2*H*P*b
  let w := P^2*t-2*H*P*a
  let p := P^2*u
  have hx (c : F) : cst P^2*(⟨t,u⟩ : D₁ F)-2*cst H*cst P*cst c =
      ⟨P^2*t-2*H*P*c,p⟩ := by
    apply QuadraticAlgebra.ext <;> simp [cst,p,pow_two]
  dsimp only at h
  rw [hx,hx] at h
  dsimp only [path]
  rw [h.1,h.2]
  constructor <;> apply QuadraticAlgebra.ext <;>
    simp [pair,Pencil.prod,dpair,dprod,pow_two,p] <;> ring

theorem quad_val (r : Polar) (v : ℝ) : (quad (jet r v)).re = quad (data r) := by
  simp [quad,jet,data,I,minor,pencil,pow_two]

theorem cubic_val (r : Polar) (v : ℝ) : (cubic (jet r v)).re = cubic (data r) := by
  simp [cubic,jet,data,J,minor,pencil,pow_two]

theorem read_index {ι : Type} {s : Scale ι}
    {X Y : ι → ℂ} {x y : Z s.K}
    (hx : CRead s X x) (hy : CRead s Y y) (hn : x ≠ 0) :
    CRead s (fun k => index (X k) (Y k)) (index x y) := by
  unfold index
  in_residue
  exact hn

theorem read_both {ι : Type} {s : Scale ι} {r : ι → Polar} {v : ι → ℝ}
    {A : Input (D₁ (Z s.K))} {x y i j : Z s.K}
    (h : Match (First s) (fun k => jet (r k) (v k)) A)
    (hi : quad A = ⟨x,i⟩) (hj : cubic A = ⟨y,j⟩) (hn : x ≠ 0) :
    CRead s (fun k => quad (data (r k))) x ∧
    CRead s (fun k => cubic (data (r k))) y ∧
    CRead s (fun k => S (r k)) (index x y) ∧
    CRead s (fun k => velocity (r k) (v k)) (rate x y i j) := by
  obtain ⟨hf,hg⟩ := (first_rules s).both h
  rw [hi] at hf
  rw [hj] at hg
  have hx : CRead s (fun k => quad (data (r k))) x := by simpa only [quad_val] using hf.val
  have hy : CRead s (fun k => cubic (data (r k))) y := by simpa only [cubic_val] using hg.val
  refine ⟨hx,hy,read_index hx hy hn,?_⟩
  have hp := hf.vel
  have hq := hg.vel
  unfold velocity rate
  in_residue
  exact hn

end
end Tidal.Tides
