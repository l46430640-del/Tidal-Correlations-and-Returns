import Tidal.Cluster.Pivot

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover

variable {A C d B η σ θ ε x y z : ℝ} {p n : ℕ} {j : Fin 2}

private theorem quarter (hx : Point x) (hy : Point y)
    (ha : gaussMap^[p] x < 1/4) (hb : 1/4 < gaussMap^[p] y) :
    digit x p ≠ digit y p := by
  have h₁ : 4 ≤ digit x p := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat,le_div_iff₀ (hx.iter p).1.1]
    linarith
  have h₂ : digit y p < 4 := by
    apply Nat.floor_lt ((one_div_pos.mpr (hy.iter p).1.1).le) |>.mpr
    rw [Nat.cast_ofNat,div_lt_iff₀ (hy.iter p).1.1]
    linarith
  omega

theorem Pivot.order (h : Pivot σ θ j p x) (hs : Streak.Sign σ) (ht : θ ≤ 1)
    (he : ε ∈ Ioo (θ*(mesh x p/4096)) (mesh x p/4096))
    (t : Rival.Trial A C d B η σ ε x y) (hb : Block bright x n p) (hp : n < p) :
    Agree p x y ∧ Order j p (gap x y) (Echo.splitAt x y) := by
  obtain ⟨ha,hv,hc⟩ := h.cross hs ht he t
  have hx := t.left.typical.1
  have hy := t.right.typical.1
  have hu : |gaussMap^[p] x-cut j| < 1/100 := h.2.trans_le (by linarith only [ht])
  refine ⟨ha,?_⟩
  unfold Order
  split
  next hj =>
    simp only [cut,hj,↓reduceIte] at hu hv hc
    have h₁ : digit x p = digit y p := by
      exact (Streak.in_two (x := gaussMap^[p] x) (by linarith only [hu])).trans
        (Streak.in_two (x := gaussMap^[p] y) (by linarith only [hv])).symm
    have h₂ : Letter.bits x p ≠ Letter.bits y p := by
      change bit _ ≠ bit _
      rcases hc with ⟨hh,hw⟩|⟨hh,hw⟩ <;> simp [bit,hh,hw.not_gt]
    refine ⟨?_,lt_of_not_ge fun hn => t.counts.1 ?_⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      have hh := hb.ones i ⟨by omega,by omega⟩
      exact first_eq (Streak.anchor hx hy ha (by omega) h₂)
    rcases lt_or_eq_of_le hn with h'|h'
    · exact label hx hy ha h'
    rw [h']
    exact h₁
  next hj =>
    simp only [cut,hj,↓reduceIte] at hu hv hc
    have h₁ : digit x p ≠ digit y p := hc.elim
      (fun u => quarter hx hy u.1 u.2) (fun u => (quarter hy hx u.1 u.2).symm)
    have h₂ : Letter.bits x p = Letter.bits y p :=
      (decide_eq_true (show gaussMap^[p] x < median by linarith [(abs_lt.mp hu).2,Streak.center.1])).trans
        (decide_eq_true (show gaussMap^[p] y < median by
          linarith [(abs_lt.mp hv).2,Streak.center.1])).symm
    exact ⟨Scale.split_eq hx hy ha h₁,lt_of_not_ge fun hg => t.bits.1
      ((Rival.History.of_last t.left t.right ha h₂).2 _ hg)⟩

variable {R s H : ℕ} {T Z : ℝ}

theorem Hit.common (h : Hit bright (grid R s H) T n n p z) (hr : Ready d z (grid R s H) T n)
    (hR : 1 < R) (hz : Z ≤ top s H) (he : ε ∈ Ioc (0:ℝ) (mesh z n))
    (hx : Base z) (hy : Base x) (ha : Agree p z x) :
    Fits R Z ε z x n := by
  have hh := close hx.typical.1 hy.typical.1 ha hr.pos h.speed
  have hl := (h.toBlock.copy hx.typical.1 hy.typical.1 ha).ones n ⟨le_rfl,h.nonempty⟩
  have hz' := h.ones n ⟨le_rfl,h.nonempty⟩
  exact hr.fits hR hz he h.clear hx hy (ha.mono h.nonempty.le)
    (by linarith only [hh,radius_pos z n hr.pos]) (by omega) (by omega)

end
end Tidal.Cluster
