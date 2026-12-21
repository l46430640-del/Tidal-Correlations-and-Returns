import Tidal.Focus.Strip

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}

namespace Strip

def Max (s : Strip) (x u v r f : V) (k : ℝ) :=
  s.Trip x u v ∧ ∀ y w z : V, s.Trip y w z → Mod r k w → Mod f k z →
    s.length y z ≤ s.length x v

theorem closed (s : Strip) :
    IsClosed {j : V × V × V | s.Trip j.1 j.2.1 j.2.2} := by
  have hh : IsClosed {j : V × V × V | ∀ i, (j.2.1 i)^2+(j.2.2 i)^2 ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hr : IsClosed {j : V × V × V | Rate j.1 (s.C.onPath j.1*j.2.1)} := by
    simp_rw [Rate.equation]
    have hc := s.C.smooth_path.continuous
    have hf : Continuous fixed := (ContinuousLinearMap.const ℝ unitInterval : ℝ →L[ℝ] V).continuous
    exact isClosed_eq continuous_fst
      ((hf.comp (show Continuous (fun j : V × V × V => j.1 0) by fun_prop)).add
        ((Volterra.integral (E := ℝ)).continuous.comp
          ((hc.comp continuous_fst).mul (continuous_fst.comp continuous_snd))))
  have he : {j : V × V × V | s.Trip j.1 j.2.1 j.2.2} =
      {j : V × V × V | ∀ i, (j.2.1 i)^2+(j.2.2 i)^2 ≤ 1} ∩
      {j : V × V × V | Rate j.1 (s.C.onPath j.1*j.2.1)} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact hh.inter hr

theorem maximum (hp : s.Period P) (r f : V) (hk : 0 ≤ k) :
    ∃ x u v : V, s.Max x u v r f k ∧ x 0 ∈ Icc 0 P ∧ Mod r k u ∧ Mod f k v := by
  obtain ⟨L,hL,hb⟩ := hp.bound
  let A := {x ∈ Run 0 L (P+L) | x 0 ∈ Icc 0 P}
  let D := (A ×ˢ (Run r k 1 ×ˢ Run f k 1)) ∩ {j : V × V × V | s.Trip j.1 j.2.1 j.2.2}
  have ha : IsCompact A := (compact _ _ _).inter_right
    (isClosed_Icc.preimage (show Continuous (fun x : V => x 0) by fun_prop))
  have hc : IsCompact D := (ha.prod ((compact r k 1).prod (compact f k 1))).inter_right s.closed
  have hi {x u v : V} (h : s.Trip x u v) (h₀ : x 0 ∈ Icc 0 P)
      (hu : Mod r k u) (hv : Mod f k v) : (x,u,v) ∈ D := by
    have hh : Slope x L := h.travel.slope fun i => by
      rw [ContinuousMap.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.first i)).trans (hb x i)
    exact ⟨⟨⟨⟨hh.bound hL (by rw [abs_of_nonneg h₀.1]; exact h₀.2),hh.modulus _⟩,h₀⟩,
      ⟨h.first,hu⟩,h.second,hv⟩,h⟩
  have hd : D.Nonempty := by
    have hz : s.Trip (fixed 0) 0 0 := ⟨by simp,by rw [mul_zero]; exact constant 0⟩
    have hm (r : V) : Mod r k 0 := by
      intro t i; simp only [Pi.zero_apply,sub_self,abs_zero]; positivity
    exact ⟨_,hi hz ⟨le_rfl,hp.positive.le⟩ (hm r) (hm f)⟩
  have hl : Continuous (fun j : V × V × V => s.length j.1 j.2.2) :=
    total_cont.comp ((s.N.smooth_path.continuous.comp continuous_fst).mul
      (continuous_snd.comp continuous_snd))
  obtain ⟨⟨x,u,v⟩,hm,ho⟩ := hc.exists_isMaxOn hd hl.continuousOn
  refine ⟨x,u,v,⟨hm.2,fun y w z hy hw hz => ?_⟩,hm.1.1.2,hm.1.2.1.2,hm.1.2.2.2⟩
  obtain ⟨y',hy',h₀,he⟩ := hp.move hy
  rw [← he]
  exact ho (hi hy' h₀ hw hz)
end Strip

end
end Tidal.Focus
