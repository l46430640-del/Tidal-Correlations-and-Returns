import Tidal.Cluster.Range
import Tidal.Rival.Pair

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {S : Set ℝ} {f : ℝ → ℝ} {K V σ : ℝ}

theorem mesh_zero (x : ℝ) : Tendsto (mesh x) atTop (𝓝 0) :=
  squeeze_zero (fun i => (positive x i).le) (mesh_bound x)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul 2)

/-- First find bases with the required common prefix and grid margins.
The target set for the right arm is chosen separately. -/
theorem stage (hf : Fiber S f K) (hc : Scale.Calibrated V σ S f)
    (w s q : ℕ) (z : ℕ → Bool) (hend : s = 0 ∨ z (s-1) = true)
    {d δ : ℝ} (hd : d ∈ Ioc (0:ℝ) (1/200000)) (hδ : 0 < δ) (hδ' : δ ≤ d) :
    ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
      (∀ l ∈ E, RightFull (D l)) → (∀ l ∈ E, ∀ ε ∈ D l, l+ε ∈ S) →
      ∀ u : ℝ, u ≤ 2*((w:ℝ)+Spelling.tally z s+1) → ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ n₀ : ℕ,
      let k := w+Spelling.tally z s
      ∃ H, ∃ a ≥ n₀, ∃ x, Base x ∧ mesh x (a+w) < v ∧
        Streak.side σ (a+w) = 1 ∧
        Hit (stencil w z) (grid R k H) (target k H) a a (a+w+(s+1)) x ∧
        Ready δ x (grid R k H) (target k H) a ∧
        (∀ ε ∈ Icc (mesh x (a+w)/1000000000) (mesh x (a+w)), exp 1 ≤ m ε ∧
          2*log (m ε) ≤ a ∧ budget u b ε ≤ top k H) ∧
        ∃ l : Fin (q+1) → ℝ, (∀ j, l j ∈ E) ∧
         (∀ j, Scale.Supply V σ (l j) S (D (l j)) f) ∧
         (∀ j, Agree (a+w+(s+1)) x (f (l j)) ∧ Delay (f (l j)) (a+w+(s+1)) j.val) ∧
         (∀ j, Abundant (D (l j)) q d (2*mesh x (a+w))) := by
  obtain ⟨hty,hf'⟩ := stencil_end w hend
  intro E he hp D hD hS u hu b R hR v hv n₀
  let k := w+Spelling.tally z s
  obtain ⟨F,hF,hp',t,ht,ht'⟩ := restrict hp hD hd.1 q
  obtain ⟨x,⟨hx,hv'⟩,ha⟩ := Rival.anchor hf (hF.trans he) hp' _
    (base_ae.and (visits hR k (hc.1.side w) hty hf'))
  have hs := alternatives ha (fun l hl => hf.image l (he (hF hl))) q
  obtain ⟨i,hi⟩ := eventually_atTop.mp
    (hs.and ((mesh_zero x).eventually_lt_const (lt_min hv (half_pos ht))))
  rw [← Nat.cast_add] at hu
  obtain ⟨H,⟨a,hn,hσ,h⟩,hr,hz,hH⟩ := (hv'.and_eventually
    ((ready hR hδ (hδ'.trans hd.2) k).and
      ((window hx.typical hu b (θ := 1/1000000000) (by constructor <;> norm_num)).and
        (eventually_ge_atTop (max i n₀))))).exists
  have hj := hH.trans ((batch_ge k H).trans hn.1)
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  obtain ⟨l,hl⟩ := (hi (a+w+s) (by omega)).1
  have hg := (hi (a+w) (by omega)).2
  have hl' (j) : Scale.Supply V σ (l j) S (D (l j)) f :=
    ⟨hc,he (hF (hl j).1),hD _ (hF (hl j).1),hS _ (hF (hl j).1)⟩
  have ha' (j) : Agree (a+w+(s+1)) x (f (l j)) ∧
      Delay (f (l j)) (a+w+(s+1)) j.val := (hl j).2
  rw [show a+(w+s+1) = a+w+(s+1) by omega] at h
  have hσ' : Streak.side σ (a+w) = 1 := by
    rw [Nat.add_comm,Streak.side,pow_add,← mul_assoc]
    exact hσ
  have hU := positive x (a+w)
  refine ⟨H,a,hj',x,hx,hg.trans_le (min_le_left ..),hσ',h,hr x a hn,?_,l,
    fun j => hF (hl j).1,hl',ha',?_⟩
  · intro ε hε
    rw [div_eq_inv_mul] at hε
    exact hz a hn (a+w) ⟨Nat.le_add_right ..,by omega⟩ ε (by simpa using hε)
  intro j
  exact ht' _ (hl j).1 _ ⟨by positivity,by linarith only [hg.trans_le (min_le_right ..)]⟩

/-- At warning w, every one of q+1 consecutive bit dates remains
possible on the same two tapes. The threshold counts ones in the
intervening word; the fraction depends on the mass of that word. -/
theorem many (hf : Fiber S f K) (hc : Scale.Calibrated V σ S f)
    (hb : ∀ l ∈ S, Base (f l)) (w s q : ℕ) (z : ℕ → Bool)
    (hend : s = 0 ∨ z (s-1) = true) :
    ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
      (∀ l ∈ E, RightFull (D l)) → (∀ l ∈ E, ∀ ε ∈ D l, l+ε ∈ S) →
      ∀ u : ℝ, u ≤ 2*((w:ℝ)+Spelling.tally z s+1) → ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ v > 0, ∀ n₀ : ℕ,
      ∃ a ≥ n₀, ∃ x, Base x ∧ ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (portion (Spelling.mass z s) q*U) ≤ volume J ∧
        ∃ l : Fin (q+1) → ℝ, (∀ j, l j ∈ E) ∧ ∀ ε ∈ J, ε ∈ Icc (U/2048) U ∧
          (∀ j, ε ∈ D (l j)) ∧ Range R s w u b ε x l f a := by
  obtain ⟨hd,δ,C,hlane⟩ := lanes z s q
  intro E he hp D hD hS u hu b R hR v hv n₀
  let k := w+Spelling.tally z s
  obtain ⟨H,a,hj',x,hx,hg,hσ',h,h₀,hz,l,hl,hl',ha',ht'⟩ :=
    stage hf hc w s q z hend hd hlane.pos hlane.le E he hp D hD hS u hu b R hR v hv n₀
  have hn' : a+w < a+w+(s+1) := by omega
  have hh := (ha' 0).1.mono hn'.le
  have hh' := (ha' 0).1.mono h.le
  have hd' := (h.toBlock.copy hx.typical.1 (hl' 0).point (ha' 0).1).split hn'
  let J := partners (grid R k H) (target k H) C (l 0) a (a+w) f (D ∘ l)
  have hU := positive x (a+w)
  refine ⟨a,hj',x,hx,mesh x (a+w),⟨hU,hg⟩,J,?_,l,hl,
    fun _ hε => range hR hc hb (D := D ∘ l) hl' hx ha' h h₀ hlane hσ' hz hε⟩
  rw [same_mesh hh]
  refine hlane.partners (D := D ∘ l) hσ' (hl' 0) hd.1 (h₀.move hh') (Nat.le_add_right ..)
    (by rw [← same_mesh hh',← same_mesh hh]; exact h.scale hn') ?_ hd'
  intro j
  rw [← same_mesh hh]
  exact ht' j

end
end Tidal.Cluster
