import Tidal.Subsequence.Odds
import Tidal.Fluctuation.Pair

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

/-! A backward step of the alignment. For a match we condition both
letters on both tails. For a deletion only the deleted slot is averaged. -/

structure Reward (F : Pair → ℝ) : Prop where
  meas : Measurable F
  unit : ∀ p, F p ∈ I
  stable : ∀ {x y u v}, Alike x u → Alike y v → F (x,y) = F (u,v)

variable {F : Pair → ℝ}

theorem Reward.integrable (h : Reward F) : Integrable F invariant :=
  bounded h.meas h.unit

theorem Reward.swap (h : Reward F) : Reward (F ∘ Prod.swap) :=
  ⟨h.meas.comp measurable_swap,fun _ => h.unit _,fun a b => h.stable b a⟩

theorem Reward.rev (h : Reward F) :
    (∫ p, (F ∘ Prod.swap) p ∂invariant) = ∫ p, F p ∂invariant := by
  rw [integral_prod _ h.swap.integrable,integral_prod_symm _ h.integrable]
  rfl

def dropLeft (F : Pair → ℝ) (p : Pair) :=
  if bit p.1 = bit p.2 then 0 else F (gaussMap p.1,p.2)

def takeTwo (F : Pair → ℝ) (p : Pair) :=
  if bit p.1 = bit p.2 then F (gaussMap p.1,gaussMap p.2) else 0

def dropRight (F : Pair → ℝ) := dropLeft (F ∘ Prod.swap) ∘ Prod.swap

theorem Reward.left (h : Reward F) : Reward (dropLeft F) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun (mbit.comp measurable_fst)
    (mbit.comp measurable_snd)) measurable_const
    (h.meas.comp ((measurable_gaussMap.comp measurable_fst).prodMk measurable_snd)),?_,?_⟩
  · intro p
    unfold dropLeft
    split
    · simp [I]
    exact h.unit _
  intro x y u v a b
  simp only [dropLeft,a.1,b.1,a.2,h.stable (Alike.refl (gaussMap u)) b]

theorem Reward.right (h : Reward F) : Reward (dropRight F) := h.swap.left.swap

theorem Reward.take (h : Reward F) : Reward (takeTwo F) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun (mbit.comp measurable_fst)
    (mbit.comp measurable_snd)) (h.meas.comp ((measurable_gaussMap.comp measurable_fst).prodMk
      (measurable_gaussMap.comp measurable_snd))) measurable_const,?_,?_⟩
  · intro p
    unfold takeTwo
    split
    · exact h.unit _
    simp [I]
  intro x y u v a b
  simp [takeTwo,a.1,b.1,a.2,b.2]

def splitAt (s d : ℝ) (F : Pair → ℝ) (p : Pair) :=
  (if bit p.1 = bit p.2 then s else d) * F p

def sameMass (F : Pair → ℝ) := ∫ p, splitAt 1 0 F p ∂invariant
def diffMass (F : Pair → ℝ) := ∫ p, splitAt 0 1 F p ∂invariant

theorem Reward.split (h : Reward F) {s d : ℝ} (hs : s ∈ I) (hd : d ∈ I) :
    Reward (splitAt s d F) := by
  refine ⟨(Measurable.ite (measurableSet_eq_fun (mbit.comp measurable_fst)
    (mbit.comp measurable_snd)) measurable_const measurable_const).mul h.meas,?_,?_⟩
  · intro p
    unfold splitAt
    obtain ⟨ha,hb⟩ := h.unit p
    have ht : (if bit p.1 = bit p.2 then s else d) ∈ I := by split <;> assumption
    exact ⟨mul_nonneg ht.1 ha,mul_le_one₀ ht.2 ha hb⟩
  intro x y u v a b
  simp only [splitAt,a.1,b.1,h.stable a b]

theorem Reward.integrate (h : Reward F) (s d : ℝ) :
    (∫ p, splitAt s d F p ∂invariant) = s*sameMass F+d*diffMass F := by
  have hs := (h.split (show (1:ℝ) ∈ I by simp [I]) (by simp [I] : (0:ℝ) ∈ I)).integrable
  have hd := (h.split (show (0:ℝ) ∈ I by simp [I]) (by simp [I] : (1:ℝ) ∈ I)).integrable
  rw [sameMass,diffMass,← integral_const_mul,← integral_const_mul,
    ← integral_add (hs.const_mul _) (hd.const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  by_cases he : bit p.1 = bit p.2 <;> simp [splitAt,he]

theorem Reward.miss (h : Reward F) :
    (∫ p, dropLeft F p ∂invariant) ≤ 13/20*sameMass F+2/5*diffMass F := by
  have hi := (h.split (show (13/20:ℝ) ∈ I by norm_num [I])
    (by norm_num [I] : (2/5:ℝ) ∈ I)).integrable
  rw [← h.integrate,integral_prod_symm _ h.left.integrable,integral_prod_symm _ hi]
  refine integral_mono h.left.integrable.integral_prod_right hi.integral_prod_right fun y => ?_
  have hf : Measurable (fun x => F (x,y)) := h.meas.comp measurable_prodMk_right
  have hu (x : ℝ) := h.unit (x,y)
  have he (x : ℝ) : dropLeft F (x,y) = flag (!bit y) x * F (gaussMap x,y) := by
    simp only [flag,dropLeft]
    cases bit x <;> cases bit y <;> simp
  simp_rw [he]
  rw [given_bits _ hf hu (fun _ _ a => h.stable a (Alike.refl _))]
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (odds_mem _ x).1 (hu x).1)
    (bounded ((h.split (by norm_num [I]) (by norm_num [I])).meas.comp measurable_prodMk_right)
      (fun x => (h.split (by norm_num [I]) (by norm_num [I])).unit (x,y)))
    (.of_forall fun x => mul_le_mul_of_nonneg_right (previous x y) (hu x).1)

theorem Reward.miss' (h : Reward F) :
    (∫ p, dropRight F p ∂invariant) ≤ 13/20*sameMass F+2/5*diffMass F := by
  have hi := h.split (show (13/20:ℝ) ∈ I by norm_num [I]) (by norm_num [I] : (2/5:ℝ) ∈ I)
  rw [dropRight,h.swap.left.rev,← h.integrate,← hi.rev]
  have he : splitAt (13/20) (2/5) F ∘ Prod.swap = splitAt (13/20) (2/5) (F ∘ Prod.swap) := by
    ext p
    simp [splitAt,eq_comm]
  rw [he,h.swap.integrate]
  exact h.swap.miss

theorem choose_odds (x : ℝ) {f : ℝ → ℝ} (hm : Measurable f) (hu : ∀ y, f y ∈ I)
    (hf' : Consistent f) :
    (∫ y, odds (bit y) x * f (gaussMap y) ∂γ) ≤
      ∫ y, (if bit x = bit y then (109:ℝ)/200 else 12/25) * f y ∂γ := by
  have hf (b : Bool) : Integrable (fun y => odds b x * (flag b y * f (gaussMap y))) γ := by
    apply Integrable.const_mul
    refine bounded ((flag_test b).meas.mul (hm.comp measurable_gaussMap)) fun y => ?_
    unfold flag
    split
    · simpa using hu (gaussMap y)
    simp [I]
  have hg (b : Bool) : Integrable (fun y => odds b x * (odds b y * f y)) γ := by
    apply Integrable.const_mul
    refine bounded ((m_odds b).mul hm) fun y => ?_
    exact ⟨mul_nonneg (odds_mem _ _).1 (hu _).1,
      mul_le_one₀ (odds_mem _ _).2 (hu _).1 (hu _).2⟩
  have he (y : ℝ) : odds (bit y) x * f (gaussMap y) =
      odds true x * (flag true y * f (gaussMap y)) +
      odds false x * (flag false y * f (gaussMap y)) := by
    cases hb : bit y <;> simp [flag,hb]
  simp_rw [he]
  rw [integral_add (hf _) (hf _),integral_const_mul,integral_const_mul,given_bits _ hm hu hf',
    given_bits _ hm hu hf',← integral_const_mul,← integral_const_mul,← integral_add (hg _) (hg _)]
  have hi : Integrable (fun y => (if bit x = bit y then (109:ℝ)/200 else 12/25) * f y) γ := by
    refine bounded ((Measurable.ite (measurableSet_eq_fun measurable_const mbit)
      measurable_const measurable_const).mul hm) fun y => ?_
    have hh : (if bit x = bit y then (109:ℝ)/200 else 12/25) ∈ I := by split <;> norm_num [I]
    exact ⟨mul_nonneg hh.1 (hu y).1,mul_le_one₀ hh.2 (hu y).1 (hu y).2⟩
  refine integral_mono ((hg _).add (hg _)) hi fun y => ?_
  simpa only [Pi.add_apply,add_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (pair_odds x y) (hu y).1

theorem Reward.hit (h : Reward F) :
    (∫ p, takeTwo F p ∂invariant) ≤ 109/200*sameMass F+12/25*diffMass F := by
  let g : Pair → ℝ := fun p => odds (bit p.2) p.1 * F (p.1,gaussMap p.2)
  have hg : Integrable g invariant := by
    have hu : Measurable (fun p : Pair => odds (bit p.2) p.1) := by
      have he (p : Pair) : odds (bit p.2) p.1 =
          if bit p.2 = true then odds true p.1 else odds false p.1 := by
        cases bit p.2 <;> simp
      simp_rw [he]
      exact Measurable.ite (measurableSet_eq_fun (mbit.comp measurable_snd) measurable_const)
        ((m_odds _).comp measurable_fst) ((m_odds _).comp measurable_fst)
    refine bounded (hu.mul (h.meas.comp
      (measurable_fst.prodMk (measurable_gaussMap.comp measurable_snd)))) fun p => ?_
    have hf := h.unit (p.1,gaussMap p.2)
    exact ⟨mul_nonneg (odds_mem _ _).1 hf.1,mul_le_one₀ (odds_mem _ _).2 hf.1 hf.2⟩
  have he : (∫ p, takeTwo F p ∂invariant) = ∫ p, g p ∂invariant := by
    rw [integral_prod_symm _ h.take.integrable,integral_prod_symm _ hg]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hv (x : ℝ) : takeTwo F (x,y) = flag (bit y) x * F (gaussMap x,gaussMap y) := by
      simp [takeTwo,flag,ite_mul]
    simp_rw [hv]
    exact given_bits _ (h.meas.comp measurable_prodMk_right) (fun x => h.unit (x,gaussMap y))
      (fun _ _ a => h.stable a (Alike.refl _))
  have hi := (h.split (show (109/200:ℝ) ∈ I by norm_num [I])
    (by norm_num [I] : (12/25:ℝ) ∈ I)).integrable
  rw [he,← h.integrate,integral_prod _ hg,integral_prod _ hi]
  exact integral_mono hg.integral_prod_left hi.integral_prod_left
    fun x => choose_odds x (h.meas.comp measurable_prodMk_left) (fun y => h.unit (x,y))
      (fun _ _ a => h.stable (Alike.refl _) a)

end
end Tidal.Subsequence
