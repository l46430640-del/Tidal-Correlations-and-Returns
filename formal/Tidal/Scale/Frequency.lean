import Tidal.Pattern.Target
import Tidal.Echo.Twins

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

open Letter (Logbook Marginal together)
open Letter.Span (frequencyAtLeast lower_density)

/-- If every hit of a word can be used at its start or one fixed
offset later, the usable positions retain half its lower frequency. -/
theorem either_offset {Q : ℕ → Prop} {a : ℝ} {k : ℕ}
    (h : frequencyAtLeast (fun i => Q i ∨ Q (k+i)) a) : frequencyAtLeast Q (a/2) := by
  intro d hd
  obtain ⟨u,hu,hv⟩ := exists_between (show 2*d < a by linarith)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (k:ℝ)
  filter_upwards [h u hv,ht.eventually_lt_const (sub_pos.mpr hu),eventually_gt_atTop 0]
    with N hn hN hp
  let F (i) : ℝ := if Q i ∧ Q i then 1 else 0
  have hm : ∑ i ∈ Finset.range N, F (k+i) ≤ ∑ i ∈ Finset.range N, F i + k := by
    have he := Finset.sum_range_add F k N
    rw [Nat.add_comm,Finset.sum_range_add F N k] at he
    have hs : (∑ i ∈ Finset.range k, F (N+i)) ≤ k := by
      exact (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (1:ℝ))
        (fun _ _ => by unfold F; split <;> norm_num)).trans (by simp)
    linarith only [he,hs,show 0 ≤ ∑ i ∈ Finset.range k, F i by
      apply Finset.sum_nonneg; intros; unfold F; split <;> norm_num]
  have hb : together (fun i => Q i ∨ Q (k+i)) (fun i => Q i ∨ Q (k+i)) N ≤
      2 * together Q Q N + k/(N:ℝ) := by
    rw [together,together,← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply le_trans (b := ∑ i ∈ Finset.range N, (F i + F (k+i)))
    · apply Finset.sum_le_sum
      intro i _
      unfold F
      split_ifs <;> grind
    rw [Finset.sum_add_distrib]
    change _ ≤ 2 * (∑ i ∈ Finset.range N, F i) + k
    linarith only [hm]
  linarith only [hn,hb,hN]

variable {x σ s A C : ℝ} {b : Logbook A C x} {p : List ℕ}

def mass (p : List ℕ) (hp : Echo.Legal p) :=
  gaussMass p.length ⟨p,rfl,hp⟩

theorem hits (hx : Point x) (hb : Marginal b) (hp : Echo.Legal p) :
    let P i := gaussMap^[i] x ∈ gaussCylinder p
    Tendsto (together P P) atTop (𝓝 (mass p hp)) := by
  intro P
  let w : GaussWords p.length := ⟨p,rfl,hp⟩
  refine (hb.lengths _ w).congr fun N => ?_
  simp only [Letter.distribution,together,b.cylinder hx,P,and_self,div_eq_mul_inv,
    mul_comm (N:ℝ)⁻¹]
  rfl

def share (p : List ℕ) (hp : Echo.Legal p) :=
  mass (p++p) (by simpa [Echo.Legal] using hp)/2

theorem share_pos (p : List ℕ) (hp : Echo.Legal p) : 0 < share p hp :=
  half_pos (mass_pos _)

/-- Repeat an odd word. The two copies have inverse branches of
opposite orientation. -/
theorem signed (hx : Point x) (hb : Marginal b) (hσ : Streak.Sign σ) (hs : Streak.Sign s)
    (hp : Echo.Legal p) (ho : Odd p.length) {Q : ℕ → Prop}
    (h : ∀ᶠ i in atTop, Streak.side σ i = s → gaussMap^[i] x ∈ gaussCylinder p → Q i) :
    frequencyAtLeast Q (share p hp) := by
  have hp' : Echo.Legal (p++p) := by simpa [Echo.Legal] using hp
  refine either_offset (k := p.length) (lower_density ?_ (hits hx hb hp'))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with i hi ht
  obtain ⟨z,hz,he⟩ := ht
  rw [gaussWord_append] at he
  have hz' := gaussWord_mem_open_unit p hp hz
  by_cases hc : Streak.side σ i = s
  · exact .inl (hN _ hi hc ⟨_,hz',he⟩)
  right
  refine hN _ (hi.trans (Nat.le_add_left ..)) ?_ ?_
  · rw [Streak.side,pow_add,ho.neg_one_pow,neg_one_mul,mul_neg,← Streak.side]
    rcases hσ.side i with h₁|h₁ <;> rcases hs with h₂|h₂ <;> grind
  rw [Function.iterate_add_apply,← he,cancel_word _ hp hz']
  exact ⟨z,hz,rfl⟩

end
end Tidal.Scale
