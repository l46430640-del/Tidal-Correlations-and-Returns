import Tidal.Stability.Initial

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! Induction in the list of spacetime directions. The dimension
of the auxiliary system changes; the comparison proof does not. -/

variable {ι : Type} [Fintype ι] {A P : ℝ} {E : System ι} {f : ℝ → Point → Vec ι}

def iter (f : Point → Vec ι) : List Point → Point → Vec ι
  | [] => f
  | v::vs => iter (D v f) vs

omit [Fintype ι] in
theorem level (g : Point → Vec (Levels ι)) (vs : List Point) (k : Fin 3) (p : Point) :
    iter (fun q => layer k (g q)) vs p = layer k (iter g vs p) := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih => exact ih (D v g)

omit [Fintype ι] in
theorem reduce (g : Point → Vec ι) (v : Point) (vs : List Point) (p : Point) :
    iter g (v::vs) p = layer 2 (iter (jet v g) vs p) :=
  level (jet v g) vs 2 p

theorem projection (k : Fin 3) (x y : Vec (Levels ι)) :
    ‖layer k x-layer k y‖ ≤ ‖x-y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x-y) (k,i)

theorem Family.orders (h : Family E A P f) (vs : List Point) :
    Stable A (fun r => iter (f r) vs) ∧
    Continuous (fun p : ℝ × Point => iter (f p.1) vs p.2) := by
  induction vs generalizing ι with
  | nil => exact ⟨h.bound,h.joint⟩
  | cons v vs ih =>
    obtain ⟨hb,hc⟩ := ih (h.extend v)
    refine ⟨fun r B => ?_,?_⟩
    · obtain ⟨C,hC,hu⟩ := hb r B
      refine ⟨C,hC,hu.mono ?_⟩
      intro s hs t ht x
      dsimp only
      rw [reduce,reduce]
      exact (projection ..).trans (hs t ht x)
    simp_rw [reduce]
    exact (smooth_layer 2).continuous.comp hc

end
end Tidal.Stability
