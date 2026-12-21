import Tidal.Insertion.Dilation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Collar Tiling

theorem repeat_piece (hp : 0 < P) (hl : v.move P = v) (hv : ∀ x, v.Valid x)
    (hu : ∀ x ∈ Ioo 0 P, u.Valid x) (h₀ : u.Germ v 0) (h₁ : u.Germ v P) :
    ∃ d : Piece, d.move P = d ∧ (∀ x, d.Valid x) ∧ ∀ x ∈ Ico 0 P, d.Germ u x := by
  let f := fun _ : Fin 1 => u.move (P/2)
  let d := pattern 0 (P/2) P f v
  have hm : Mesh 0 P (P/2) 1 := ⟨one_pos,by positivity,by push_cast; ring⟩
  have hh : P-0 ≤ P := by simp
  have hg := hm.periodic hh
  let c := centers (N := 1) 0 (P/2) P
  have hc (i : Fin 1 × ℤ) : c i = P/2+i.2*P := by
    simp [c,centers,site,Fin.eq_zero i.1]
  have ht (i : Fin 1 × ℤ) : (f i.1).move (-c i) = u.move (-(i.2 • P)) := by
    rw [hc,zsmul_eq_mul]
    simp only [f,Piece.move_add]
    congr 1; ring
  have edge (x) (hx : ¬∃ i, inside (P/2) c x i) : d.Germ v x := by
    apply hg.exterior hx
    intro i hi
    change ((f i.1).move (-c i)).Germ v x
    rw [ht]
    have hj : v.move (-(i.2 • P)) = v := by
      rw [← neg_zsmul]
      simpa using ((Piece.loop hl).zsmul (-i.2)) 0
    have he : u.Germ v (x + -(i.2 • P)) := by
      change |x-c i| = P/2 at hi
      rw [hc] at hi
      rw [zsmul_eq_mul]
      rcases (abs_eq (by positivity : 0 ≤ P/2)).mp hi with h|h
      · rwa [show x + -(i.2*P) = P by linarith]
      rwa [show x + -(i.2*P) = 0 by linarith]
    simpa only [hj] using he.move
  have mid (x) (i) (hi : inside (P/2) c x i) : d.Germ (u.move (-(i.2 • P))) x := by
    rw [← ht]
    exact hg.interior hi (fun j => f j.1) v
  refine ⟨d,hm.loop hh hl f,fun x => ?_,fun x hx => ?_⟩
  · by_cases he : ∃ i, inside (P/2) c x i
    · obtain ⟨i,hi⟩ := he
      exact (mid x i hi).valid (Piece.Valid.move
        (hu _ (by rw [zsmul_eq_mul,← sub_eq_add_neg]; exact hm.bounds hi)))
    exact (edge _ he).valid (hv x)
  rcases hx.1.eq_or_lt with h|h
  · subst x
    exact (edge 0 (by
      rintro ⟨i,hi⟩
      exact Moor.outside hp hh _ (hm.bounds hi))).trans h₀.symm
  have hi : inside (P/2) c x (0,0) := by
    simp only [Collar.inside,hc,Int.cast_zero,zero_mul,add_zero]
    rw [abs_lt]; constructor <;> linarith [hx.2]
  simpa using mid x (0,0) hi

theorem develop (hp : 0 < P) (h : Homogeneous.Branch P g)
    (hu : ∀ x ∈ Ioo 0 P, u.Valid x)
    (h₀ : u.Germ (g.record E) 0) (h₁ : u.Germ (g.record E) P) :
    ∃ G, Solution P G ∧ ∀ x ∈ Ico 0 P, (G.record E).Germ u x := by
  obtain ⟨d,hl,hd,he⟩ := repeat_piece hp (h.toSolution.loop E) (h.toSolution.valid E) hu h₀ h₁
  have ht := (he 0 ⟨le_rfl,hp⟩).trans h₀
  rw [h.seed E] at ht
  have hh : 0 < Moor.energy (Moor.data E d) 0 := by
    have hi := Homogeneous.active E (Homogeneous.density g E) (Homogeneous.velocity g E)
      (Homogeneous.twist g E) (g.f (E,0)) (g.q (0,0)) 0 (h.forward E).ne'
    simpa only [Moor.energy,Amplify.W,Amplify.Y,Amplify.M,Amplify.N,Moor.at_point ht E]
      using hi
  obtain ⟨G,hG⟩ := Reduced.global hd hl hp ⟨_,hh⟩
  exact ⟨G,hG.toSolution,by rw [World.inverse hG hd]; exact he⟩

end
end Tidal.Insertion
