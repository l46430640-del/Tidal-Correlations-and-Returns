import Tidal.Cluster.Order
import Tidal.Cluster.Many

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y θ α v U K σ : ℝ} {E S : Set ℝ} {f : ℝ → ℝ}

theorem interval {D : Fin 2 → Set ℝ} (hU : 0 < U) (ht : 0 < θ)
    (he : 2*θ+2*α = 1)
    (h : ∀ j, Abundant (D j) 1 (2*θ) U) :
    ∃ J : Set ℝ, ENNReal.ofReal (2*(α*U)) ≤ volume J ∧
      ∀ ε ∈ J, ε ∈ Ioo (θ*U) U ∧ ∀ j, ε ∈ D j := by
  have hm : volume (missing (q := 1) (U/2) D) ≤ ENNReal.ofReal (θ*U) := by
    rw [show θ*U = 2*θ*(U/2) by ring]
    exact miss (by positivity) (half_pos hU) (by rw [show 2*(U/2) = U by ring]; exact h)
  refine ⟨Ioo (θ*U) U \ missing (q := 1) (U/2) D,?_,?_⟩
  · apply le_trans _ le_measure_sdiff
    rw [Real.volume_Ioo]
    refine le_trans ?_ (tsub_le_tsub_left hm _)
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [congrArg (fun a => a*U) he])
  rintro ε ⟨hε,hg⟩
  refine ⟨hε,fun j => by_contra fun hn => hg (mem_biUnion (Finset.mem_univ j) ?_)⟩
  rw [show 2*(U/2) = U by ring]
  exact ⟨⟨(mul_pos ht hU).trans hε.1,hε.2⟩,hn⟩

/-- A choice of two tails with prescribed split dates on a common
interval of amplitudes. The last large digit may itself change. -/
def Choices (σ r : ℝ) (P : Fin 2 → ℕ → ℕ → ℕ → Prop) :=
  ∀ {θ}, θ ∈ Ioc (0:ℝ) 1 → ∀ {E : Set ℝ} {z : ℝ} {f : ℝ → ℝ}, Rival.Reaches (f '' E) z →
    ∀ᶠ i in atTop, ∃ l : Fin 2 → ℝ, ∀ j, l j ∈ E ∧ Agree (i+1) z (f (l j)) ∧
      ∀ {x}, x = f (l j) → ∀ {n}, Block bright x n (i+1) → n ≤ i → 16 ≤ Rival.jump x i →
      ∀ {ε}, ε ∈ Ioo (θ*(r*mesh x (i+1))) (r*mesh x (i+1)) →
      ∀ {A C d B η y}, Rival.Trial A C d B η σ ε x y →
        Rival.History x y i ∧ P j i (gap x y) (Echo.splitAt x y)

variable {R s H n i : ℕ} {T Z ε d z : ℝ}

theorem Hit.jumps (h : Hit bright (grid R s H) T n n (i+1) z)
    (hr : Ready (1/200000) z (grid R s H) T n) :
    16 ≤ Rival.jump z i := by
  have hp : 256 ≤ T := by linarith only [hr.count,Nat.cast_nonneg (α := ℝ) n]
  have h₁ : Q z i^2 ≤ T*Q z n^2 := h.penult
  have h₂ := mul_le_mul_of_nonneg_right hp (sq_nonneg (Q z i))
  have h₃ := mul_le_mul_of_nonneg_left h₁ hr.pos.le
  have h₄ := pow_le_pow_left₀ (mul_pos hr.pos (Q_pos ..)).le h.speed 2
  rw [mul_pow] at h₄
  rw [Rival.jump,le_div_iff₀ (Q_pos ..)]
  nlinarith only [h₂,h₃,h₄,Q_pos z (i+1)]

theorem Hit.tapes (h : Hit bright (grid R s H) T n n (i+1) z)
    (hr : Ready d z (grid R s H) T n)
    (hR : 1 < R) (hz : Z ≤ top s H) (he : ε ∈ Ioc (0:ℝ) (mesh z n))
    (h₀ : Base z) (hx : Base x) (hy : Base y) (ha : Agree (i+1) z x)
    (hh : Rival.History x y i) (hu : |x-y| ≤ mesh z (i+1)) :
    Fits R Z ε z x n ∧ Fits R Z ε z y n := by
  have hf := h.common hr hR hz he h₀ hx ha
  have hn : n ≤ i := Nat.le_of_lt_succ h.nonempty
  have hp := hf.history.trans (show Rival.History x y n from
    ⟨hh.1.mono hn,fun _ hl => hh.2 _ (hl.trans hn)⟩)
  have h₁ := close h₀.typical.1 hx.typical.1 ha hr.pos h.speed
  have h₂ : mesh z (i+1) ≤ radius z n T := by
    rw [radius,mesh,mesh,div_div,mul_comm _ (T^2),← mul_pow]
    exact one_div_le_one_div_of_le (pow_pos (mul_pos hr.pos (Q_pos ..)) _)
      (pow_le_pow_left₀ (mul_pos hr.pos (Q_pos ..)).le h.speed _)
  have hd : |z-y| ≤ 8*radius z n T := by
    linarith only [abs_sub_le z x y,h₁,hu,h₂,radius_pos z n hr.pos]
  exact ⟨hf,hp,fun _ hi _ hs => hr.display hR hz h.clear hi
    (hr.sample he h₀.typical.1 hy.typical.1 hp.1 hd hi hs)⟩

theorem binary {r : ℝ} {P : Fin 2 → ℕ → ℕ → ℕ → Prop}
    (hr : r ∈ Ioc (0:ℝ) (1/4096)) (hP : Choices σ r P) (hf : Fiber S f K) (hs : Streak.Sign σ) (s : ℕ)
    (he : E ⊆ S) (hp : 0 < volume E) {D : ℝ → Set ℝ}
    (hD : ∀ l ∈ E, RightFull (D l)) {c : ℝ} (hc : c ≤ 2*((s:ℝ)+1)) (b : ℝ)
    {R : ℕ} (hR : 1 < R) (hv : 0 < v) (ha : α ∈ Ioo (0:ℝ) (1/2)) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ x, Base x ∧ ∃ U ∈ Ioo (0:ℝ) v, ∃ J : Set ℝ, ENNReal.ofReal (2*(α*U)) ≤ volume J ∧
      ∃ l : Fin 2 → ℝ, (∀ j, l j ∈ E) ∧ ∀ ε ∈ J, ε ∈ Ioo (0:ℝ) U ∧ exp 1 ≤ m ε ∧
        2*log (m ε) ≤ n ∧ ∀ j, ε ∈ D (l j) ∧ ∀ A C d B η y,
        Rival.Trial A C d B η σ ε (f (l j)) y →
        P j (n+s) (gap (f (l j)) y) (Echo.splitAt (f (l j)) y) ∧
          Fits R (budget c b ε) ε x (f (l j)) n ∧ Fits R (budget c b ε) ε x y n := by
  let θ := 1/2-α
  have ht : θ ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,by unfold θ; linarith [ha.1]⟩
  have ht₁ := ht.1
  obtain ⟨F,hF,hp',t,ht',hD'⟩ := restrict hp hD (by positivity : 0 < 2*θ) 1
  obtain ⟨x,⟨hx,hv'⟩,hx'⟩ := Rival.anchor hf (hF.trans he) hp' _
    (base_ae.and (visits (u := bright) hR s hs (Spelling.tally_true s) rfl))
  obtain ⟨i,hi⟩ := eventually_atTop.mp ((hP ht hx').and
    ((mesh_zero x).eventually_lt_const (lt_min hv ht')))
  have hr₁ := hr.1
  have hr₂ : θ*r ≤ r := mul_le_of_le_one_left hr₁.le ht.2
  obtain ⟨H,⟨n,hn,_,h⟩,hd,hw,hH⟩ := (hv'.and_eventually
    ((ready hR (by norm_num : (0:ℝ) < 1/200000) le_rfl s).and
      ((window hx.typical hc b (θ := θ*r) ⟨by positivity,by linarith [hr.2]⟩).and
        (eventually_ge_atTop (max i n₀))))).exists
  obtain ⟨hi',hn'⟩ := max_le_iff.mp (hH.trans ((batch_ge s H).trans hn.1))
  obtain ⟨l,hl⟩ := (hi (n+s) (by omega)).1
  let p := n+(s+1)
  let U := r*mesh x p
  have hU : 0 < U := mul_pos hr₁ (positive x p)
  have h₁ : U ≤ mesh x p := mul_le_of_le_one_left (positive ..).le (by linarith [hr.2])
  have h₂ := h₁.trans_lt (hi p (by unfold p; omega)).2
  obtain ⟨J,hJ,hj⟩ := interval (D := D ∘ l) hU ht.1
    (show 2*θ+2*α = 1 by unfold θ; ring) fun j =>
      hD' _ (hl j).1 U ⟨hU,h₂.trans_le (min_le_right ..)⟩
  refine ⟨n,hn',x,hx,U,⟨hU,h₂.trans_le (min_le_left ..)⟩,J,hJ,l,
    fun j => hF (hl j).1,?_⟩
  intro ε hε
  obtain ⟨hh,hv⟩ := hj _ hε
  have hh' := (mul_pos ht.1 hU).trans hh.1
  have hp := hh.2.le.trans h₁
  obtain ⟨hm,hc,hz⟩ := hw n hn p ⟨Nat.le_add_right ..,le_rfl⟩ ε
    ⟨by rw [mul_assoc]; exact hh.1.le,hp⟩
  have hu := hp.trans (mesh_anti x h.nonempty.le)
  refine ⟨⟨hh',hh.2⟩,hm,hc,fun j => ⟨hv j,?_⟩⟩
  intro A C d B η y tr
  have hag : Agree (n+s+1) x (f (l j)) := (hl j).2.1
  have hj : 16 ≤ Rival.jump (f (l j)) (n+s) := by
    exact (h.jumps (hd x n hn)).trans_eq (Rival.same hag).2
  obtain ⟨hy,ho⟩ := (hl j).2.2 rfl (h.toBlock.copy hx.typical.1 tr.left.typical.1 hag)
    (Nat.le_add_right ..) hj (by rw [← same_mesh hag]; exact hh) tr
  have hh₁ : 6*ε ≤ mesh x p := by
    linarith only [hh.2,mul_le_mul_of_nonneg_right hr.2 (positive x p).le,positive x p]
  exact ⟨ho,h.tapes (hd x n hn) hR hz ⟨hh',hu⟩ hx tr.left tr.right hag hy (tr.upper.trans hh₁)⟩

end
end Tidal.Cluster
