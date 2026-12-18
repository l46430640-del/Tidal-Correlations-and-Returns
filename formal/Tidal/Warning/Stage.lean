import Tidal.Warning.Trials
import Tidal.Warning.Partners

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
variable {S E : Set ℝ} {D : ℝ → Set ℝ} {f : ℝ → ℝ}
  {v : ℕ → Bool} {K V σ d u b t : ℝ} {R w s : ℕ}

/-- Use the free entrance digit when the warning is zero. For a
positive warning the preceding digit is already part of the block. -/
theorem stage (hf : Fiber S f K) (hc : Scale.Calibrated V σ S f)
    (hb : ∀ l ∈ S, Base (f l)) (hs : 0 < s) (hend : v (s-1) = true)
    (hd : d ∈ Ioc (0:ℝ) (1/200000))
    (he : E ⊆ S) (hp : 0 < volume E)
    (hD : ∀ l ∈ E, RightFull (D l)) (hS : ∀ l ∈ E, ∀ ε ∈ D l, l+ε ∈ S)
    (hu : u ≤ 2*((w:ℝ)+Spelling.tally v s+1)) (b : ℝ) (hR : 1 < R) (ht : 0 < t) :
    let k := w+Spelling.tally v s
    ∃ H a x, Base x ∧ mesh x (a+w) < t ∧ Streak.side σ (a+w) = 1 ∧
      Hit (stencil w v) (grid R k H) (target k H) a a (a+w+(s+1)) x ∧
      Ready d x (grid R k H) (target k H) a ∧
      (∀ ε ∈ Icc (d*mesh x (a+w)) (mesh x (a+w)), exp 1 ≤ m ε ∧
        2*log (m ε) ≤ a ∧ budget u b ε ≤ top k H) ∧
      ∃ l : Fin 3 → ℝ, (∀ j, l j ∈ E) ∧
        (∀ j, Scale.Supply V σ (l j) S (D (l j)) f) ∧
        (∀ j, Agree (a+w+(s+1)) x (f (l j)) ∧ Prefix (f (l j)) (a+w+(s+1)) j) ∧
        (∀ j, Abundant (D (l j)) 2 d (2*mesh x (a+w))) ∧
        (∀ j, gaussMap^[a+w] (f (l j)) ≤ d) ∧ Flat (f (l 0)) (a+w) d := by
  obtain ⟨hty,hf'⟩ := stencil_end w (.inr hend)
  intro k
  let M := max 400000000 ⌈1/d⌉₊
  have hM : 400000000 ≤ M := le_max_left ..
  have hr : 1/d ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  obtain ⟨F,hF,hp',t',ht',hr'⟩ := Cluster.restrict hp hD hd.1 2
  obtain ⟨x,⟨hx,hv⟩,ha⟩ := Rival.anchor hf (hF.trans he) hp' _
    (base_ae.and (marked_visits hM hR k (hc.1.side w) hty hf'))
  have hch := choices ha (fun l hl => hb l (he (hF hl)))
  obtain ⟨i,hi⟩ := eventually_atTop.mp
    (hch.and ((mesh_zero x).eventually_lt_const (lt_min ht (half_pos ht'))))
  rw [← Nat.cast_add] at hu
  obtain ⟨H,⟨a,hn,hσ,hprev,hbig,h⟩,hready,hz,hH⟩ := (hv.and_eventually
    ((ready hR hd.1 hd.2 k).and
      ((window hx.typical hu b (θ := d) ⟨hd.1,hd.2.trans (by norm_num)⟩).and
        (eventually_ge_atTop (i+1))))).exists
  have hj := hH.trans ((batch_ge k H).trans hn.1)
  obtain ⟨l,hl⟩ := (hi (a+w+s) (by omega)).1
  have hg := (hi (a+w) (by omega)).2
  have hl' (j) : Scale.Supply V σ (l j) S (D (l j)) f :=
    ⟨hc,he (hF (hl j).1),hD _ (hF (hl j).1),hS _ (hF (hl j).1)⟩
  have ha' (j) : Agree (a+w+(s+1)) x (f (l j)) ∧
      Prefix (f (l j)) (a+w+(s+1)) j := (hl j).2
  rw [show a+(w+s+1) = a+w+(s+1) by omega] at h
  have hσ' : Streak.side σ (a+w) = 1 := by
    rw [Nat.add_comm,Streak.side,pow_add,← mul_assoc]
    exact hσ
  have hU := positive x (a+w)
  have large (j) (n) (hn : a ≤ n) (hn' : n ≤ a+w) : 1/d ≤ digit (f (l j)) n := by
    rw [← label hx.typical.1 (hl' j).point (ha' j).1 (by omega : n < a+w+(s+1))]
    exact hr.trans (Nat.cast_le.mpr (hbig n ⟨hn,by omega⟩ (if_pos (by omega))))
  refine ⟨H,a,x,hx,hg.trans_le (min_le_left ..),hσ',h,hready x a hn,
    hz a hn (a+w) ⟨Nat.le_add_right ..,by omega⟩,l,fun j => hF (hl j).1,hl',ha',?_,
    fun j => small (hl' j).point hd.1 (large j _ (by omega) le_rfl),flat (hl' 0).point hd.1 ?_⟩
  · intro j
    exact hr' _ (hl j).1 _ ⟨by positivity,by linarith only [hg.trans_le (min_le_right ..)]⟩
  by_cases hw : w = 0
  · subst w
    rw [← label hx.typical.1 (hl' 0).point (ha' 0).1 (by omega : a+0-1 < a+0+(s+1))]
    exact hr.trans (Nat.cast_le.mpr hprev)
  exact large 0 _ (by omega) (by omega)

end
end Tidal.Warning
