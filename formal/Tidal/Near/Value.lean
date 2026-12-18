import Tidal.Near.Ends

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

namespace Side
variable (σ : Side) {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem value {q k a b : R} (e : Pencil.Shape q k a b) :
    Pencil.S (Pencil.mu a b (cx (σ.sign*k))) =
      cx (Pencil.index (1+σ.target q*(1+σ.target q)) (σ.target q*(1+σ.target q))) := by
  have hm : Pencil.mu a b (cx (σ.sign*k)) = cx (-σ.sign*q) := by
    have hn : σ.sign*k-b ≠ 0 := by
      cases σ with
      | incoming => simp only [sign,neg_one_mul]; linarith only [e.positive,e.radius]
      | outgoing => simpa [sign] using (sub_pos.mpr e.gaps.1).ne'
    rw [Pencil.mu,← map_sub,← map_sub,div_eq_iff ((map_ne_zero _).mpr hn),← map_mul]
    congr 1
    cases σ <;> simp only [sign,neg_one_mul,neg_neg,one_mul] <;>
      first | linear_combination e.second-e.first | linear_combination -e.second-e.first
  have hp : (-σ.sign*q)*(1+-σ.sign*q) = σ.target q*(1+σ.target q) := by
    cases σ <;> simp [sign,target]
    ring
  rw [Pencil.S,hm,show cx (-σ.sign*q)*(1+cx (-σ.sign*q)) =
    cx (σ.target q*(1+σ.target q)) by simp only [← hp,map_mul,map_add,map_one]]
  simp only [Pencil.index,map_div₀,map_pow,map_mul,map_ofNat,map_add,map_one]

theorem special {H P q k a b h : R} (e : Sweep H P q k a b) (hh : P*h = σ.sign*|P|) :
    Pencil.S (Pencil.mu a b (point H P h 0)) =
      cx (Pencil.index (1+σ.target q*(1+σ.target q)) (σ.target q*(1+σ.target q))) := by
  rw [← σ.value e.toShape]
  have hp : point H P h 0 = cx (σ.sign*k) := by
    simp only [point,hh,mul_zero,zero_div,e.span,mul_div_assoc]
    rfl
  rw [hp]

variable {ι : Type} {s : Scale ι} {f : ι → ℝ} {q : s.K}

theorem kasner_read (hf : Read s f q) (hq : 1 < q) :
    Read s (fun i => Ranks.Kasner (σ.target (f i)))
      (Pencil.index (1+σ.target q*(1+σ.target q)) (σ.target q*(1+σ.target q))) := by
  have ht : Read s (fun i => σ.target (f i)) (σ.target q) := by
    cases σ
    · exact hf
    exact hf.sub (Read.one s)
  have hp : 0 < σ.target q := by
    cases σ
    · exact zero_lt_one.trans hq
    exact sub_pos.mpr hq
  simp only [Ranks.Kasner,Pencil.index]
  in_residue

end Side

end
end Tidal.Zoom
