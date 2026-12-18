import Tidal.Watch.Contrast
import Tidal.Selection.Powers

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y ε K : ℝ} {a : ℕ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- The paired phases on the initial slice have separation
comparable to ε. -/
def ScalePair (x y ε L : ℝ) :=
  exp (-m ε-L) ≤ |x-y| ∧ |x-y| ≤ exp (-m ε+L)

def Sampled (x ε : ℝ) (a : ℕ) (p : ℝ) :=
  |p-gaussMap^[a] x| ≤ exp (-(2*m ε))

variable {L p q : ℝ}

theorem ScalePair.of_bounds {P Q : ℝ} (he : 0 < ε) (hp : P ≤ L) (hq : Q ≤ L)
    (h₁ : ε ≤ P*|x-y|) (h₂ : |x-y| ≤ Q*ε) : ScalePair x y ε L := by
  have ht : L ≤ exp L := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  unfold ScalePair m
  rw [neg_neg,exp_sub,exp_add,exp_log he,div_le_iff₀ (exp_pos _),mul_comm,mul_comm ε]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (hp.trans ht) (abs_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (hq.trans ht) he.le)⟩

theorem time_nonneg (x : ℝ) (a : ℕ) : 0 ≤ time x a :=
  mul_nonneg zero_le_two (log_nonneg (Q_lower _ _))

theorem ScalePair.contrast (h : ScalePair x y ε L) (hx : Point x) (hy : Point y)
    (ha : Agree a x y) (hL : 0 ≤ L) (hK : L+5 ≤ K) (hm : L+5 ≤ m ε)
    (hp : Sampled x ε a p) (hq : Sampled y ε a q) :
    exp (time x a-m ε-K) ≤ |p-q| ∧ |p-q| ≤ exp (time x a-m ε+K) ∧
      |q-gaussMap^[a] x| ≤ exp (time x a-m ε+K) ∧
        exp (-(2*m ε)) ≤ exp (time x a-m ε+K) := by
  obtain ⟨hu,hv⟩ := expansion_bounds hx hy ha
  have hl := (mul_le_mul_of_nonneg_left h.1 (exp_pos (time x a)).le).trans hu
  have hr := hv.trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
  rw [← exp_add] at hl
  rw [mul_assoc,← exp_add] at hr
  let d := time x a+(-m ε-L)
  let e := time x a+(-m ε+L)
  have h₆ : (6:ℝ) ≤ exp 5 := by linarith only [add_one_le_exp (5:ℝ)]
  have h₅ (u v : ℝ) (hh : u+5 ≤ v) : 6*exp u ≤ exp v := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h₆ (exp_pos u).le).trans (by rwa [← exp_add,exp_le_exp])
  have h₁ := h₅ (-(2*m ε)) d (by unfold d; linarith only [hm,time_nonneg x a])
  have h₂ := h₅ (time x a-m ε-K) d (by unfold d; linarith only [hK])
  have h₃ := h₅ e (time x a-m ε+K) (by unfold e; linarith only [hK])
  have h₄ : exp d ≤ exp e := exp_le_exp.mpr (by unfold d e; linarith only [hL])
  unfold Sampled at hp hq
  have h₇ := abs_sub_le (gaussMap^[a] x) p (gaussMap^[a] y)
  rw [abs_sub_comm _ p] at h₇
  have h₈ := abs_sub_le p q (gaussMap^[a] y)
  have h₉ := abs_sub_le q (gaussMap^[a] y) (gaussMap^[a] x)
  rw [abs_sub_comm (gaussMap^[a] y)] at h₉
  have h₀ := abs_sub_le p (gaussMap^[a] x) q
  rw [abs_sub_comm (gaussMap^[a] x) q] at h₀
  change exp d ≤ _ at hl
  change _ ≤ 4*exp e at hr
  refine ⟨by linarith only [hl,h₁,h₂,hp,hq,h₇,h₈,exp_pos d],?_,?_,?_⟩ <;>
    linarith only [hr,h₁,h₃,h₄,hp,hq,h₉,h₀,exp_pos e]

/-- Precision P counts nats in a scalar report. At high precision
the two reports certify the first differing index. Below the lower
limit even the same scalar is admissible on both sides. -/
structure Balance (x y ε : ℝ) (a : ℕ) (p q K : ℝ) : Prop where
  before : a ≤ gap x y
  signal : exp (time x a-m ε-K) ≤ |p-q| ∧ |p-q| ≤ exp (time x a-m ε+K)
  recover : ∀ P : ℝ, m ε+K*log (m ε) ≤ time x a+P →
    ∀ u v : ℝ, |u-p| ≤ exp (-P) → |v-q| ≤ exp (-P) →
      First (differs u v) (gap x y-a)
  common : ∀ P : ℝ, time x a+P ≤ m ε-K →
    ∃ u, |u-p| ≤ exp (-P) ∧ |u-q| ≤ exp (-P) ∧
      ∀ r, Sampled x ε a r → |u-r| ≤ exp (-P)

theorem Balance.index (h : Balance x y ε a p q K) {u v P : ℝ}
    (hP : m ε+K*log (m ε) ≤ time x a+P)
    (hu : |u-p| ≤ exp (-P)) (hv : |v-q| ≤ exp (-P)) :
    gap x y = a + gap u v := by
  have he : gap u v = gap x y-a := first_eq (h.recover _ hP u v hu hv)
  rw [he,Nat.add_sub_of_le h.before]

theorem Bracket.round (h : Bracket x y ε a K) {J : ℝ}
    (hJ : K+1 ≤ J) (hm : 1 ≤ log (m ε)) (hb : J*log (m ε) ≤ m ε)
    (hp : Sampled x ε a p) (hq : Sampled y ε a q) {P u v : ℝ}
    (hP : m ε+J*log (m ε) ≤ time x a+P)
    (hu : |u-p| ≤ exp (-P)) (hv : |v-q| ≤ exp (-P)) :
    First (differs u v) (gap x y-a) := by
  let R := exp (time x a-m ε-J*log (m ε))
  have hr : 2*R ≤ radius x ε a (-K) := by
    unfold radius R
    rw [← exp_log two_pos,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hJ (zero_le_one.trans hm),hm,log_two_lt_d9]
  have he : exp (-(2*m ε)) ≤ R := exp_le_exp.mpr (by linarith only [hb,time_nonneg x a])
  have hs : exp (-P) ≤ R := exp_le_exp.mpr (by linarith only [hP])
  unfold Sampled at hp hq
  exact h.predict (by linarith only [hu,hs,hp,he,hr,abs_sub_le u p (gaussMap^[a] x)])
    (by linarith only [hv,hs,hq,he,hr,abs_sub_le v q (gaussMap^[a] y)])

theorem Shared.balance (ht : Shared x Y D) (hL : 0 ≤ L)
    (hlip : ∀ ε ∈ D, ScalePair x (Y ε) ε L) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ a ≤ depth x ε, ∀ p q,
      Sampled x ε a p → Sampled (Y ε) ε a q → Balance x (Y ε) ε a p q K := by
  obtain ⟨J,hJ,hb⟩ := ht.bracket
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  let K := J+L+6
  have hm := m_top.mono_left (nhdsWithin_mono 0 ht.positive)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,hm.eventually (eventually_ge_atTop (L+5)),
    (tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop 1),
    hm.eventually (Selection.log_dominated 1 K)] with ε hε hb he hu hv a ha p q hp hq
  have b := hb a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (hlip _ hε).contrast (hr.point _ hx) (hr.point _ (hy _ hε))
    b.agree hL (by unfold K; linarith : L+5 ≤ K) he hp hq
  rw [pow_one] at hv
  refine ⟨b.before,⟨h₁,h₂⟩,fun _ hP _ _ h₅ h₆ =>
    b.round (by unfold K; linarith) hu hv hp hq hP h₅ h₆,?_⟩
  intro P hP
  have hd : exp (time x a-m ε+K) ≤ exp (-P) := exp_le_exp.mpr (by linarith)
  refine ⟨gaussMap^[a] x,?_,?_,fun r hr => ?_⟩ <;> rw [abs_sub_comm]
  · exact hp.trans (h₄.trans hd)
  · exact h₃.trans hd
  exact hr.trans (h₄.trans hd)

end
end Tidal.Watch
