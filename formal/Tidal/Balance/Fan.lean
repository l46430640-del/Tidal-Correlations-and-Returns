import Tidal.Balance.Equalizer

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Entropy (Point digit point_ae)
open Warning (zone error)

def fan (h : ℝ) (A : Set ℝ) := ⋃ i : ℕ, arc (h+i) A

variable {A : Set ℝ} {h : ℝ} {v : ℕ → Bool} {s n j : ℕ} {f : ℝ → ℝ}

theorem fan_meas (h : ℝ) (hA : MeasurableSet A) : MeasurableSet (fan h A) :=
  MeasurableSet.iUnion (fun _ => arc_meas _ hA)

theorem fan_open (hh : 1 ≤ h) : fan h A ⊆ J :=
  iUnion_subset fun _ => arc_open (hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem fan_size (hh : 1 ≤ h) (hA : MeasurableSet A) :
    phase.real (fan h A) = load (bank h) A := by
  have hd : Pairwise (Function.onFun Disjoint (fun i : ℕ => arc (h+i) A)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩ ⟨y,⟨_,hy⟩,he⟩
    simp only [gaussInv,one_div,inv_inj] at he
    rcases lt_or_gt_of_ne hij with h|h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [hx.2,hy.1]
    have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [hx.1,hy.2]
  rw [← load_flat,load,fan,integral_iUnion (fun _ => arc_meas _ hA) hd
    flat_law.int.integrableOn,← (bank_sum hh A).tsum_eq]
  exact tsum_congr fun _ => (load_flat _).trans
    (arc_size (hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hA)

theorem volume_of (ha : A ⊆ J) : volume A = ENNReal.ofReal (phase.real A) := by
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),phase,
    Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr ha]

private theorem fan_three (A : Set ℝ) :
    (Ioo (0:ℝ) (1/3) ∩ gaussMap ⁻¹' A : Set ℝ) =ᵐ[phase] fan 3 A := by
  filter_upwards [point_ae] with x hx
  apply propext
  constructor
  · rintro ⟨ht,ha⟩
    have hh : 3 ≤ digit x 0 := Nat.le_floor (by
      rw [Nat.cast_ofNat,Function.iterate_zero_apply,le_div_iff₀ hx.1.1]; linarith [ht.2])
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hh
    have he : 1/x = digit x 0+gaussMap x := hx.reciprocal 0
    rw [hi,Nat.cast_add,Nat.cast_ofNat] at he
    exact mem_iUnion.mpr ⟨i,_,⟨ha,(hx.iter 1).1⟩,by rw [gaussInv,← he,one_div_one_div]⟩
  intro he
  obtain ⟨i,t,⟨ht,hj⟩,rfl⟩ := mem_iUnion.mp he
  refine ⟨⟨hx.1.1,one_div_lt_one_div_of_lt (by norm_num)
    (by linarith [hj.1,Nat.cast_nonneg (α := ℝ) i] : 3 < (3:ℝ)+i+t)⟩,?_⟩
  have hv : gaussInv (3+i) t = branch (i+2) t := by unfold branch; push_cast; ring_nf
  rw [mem_preimage,hv,Fluctuation.branch_gauss hj]
  exact ht

theorem zone_law (v : ℕ → Bool) (s : ℕ) (b : Bool) :
    load pool (post v s (follow b)) = 3*phase.real (zone v s b) := by
  have he : zone v s b = Ioo (0:ℝ) (1/3) ∩ gaussMap ⁻¹' (post v s (follow b)) := by
    ext x
    cases b <;> simp [zone,post,follow,color,Subsequence.letter,Function.iterate_succ_apply]
  rw [show pool = fun x => 3*bank 3 x from rfl,load_mul,
    ← fan_size (by norm_num) (post_meas _ _ (follow_meas _)),he,
    measureReal_def,measureReal_def,measure_congr (fan_three _)]

theorem error_eq (j : ℕ) : error j = value pool alternating (2*j-1) := by
  have h0 := zone_law alternating (2*j-1) false
  have h1 := zone_law alternating (2*j-1) true
  simp only [follow,Bool.false_eq_true,if_false,if_true,post_all] at h0 h1
  unfold Warning.error Warning.area value
  linarith only [h0,h1]

theorem value_eq (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) :
    value f v s = (load f (post v s (follow false))+load f (post v s (follow true)))/3 := by
  simp [value,follow,post_all]

theorem value_max (hf : Past f) (h₀ : v 0 = true) (hv : v n = true)
    (hj : tally v (n+1) = j) :
    value f v (n+1) ≤ value f alternating (2*j-1) := by
  subst j
  rw [value_eq,value_eq f alternating]
  gcongr
  · exact hf.below (post_meas _ _ (follow_meas _)) (line_meas ..) (extremal h₀ hv false)
  exact hf.below (post_meas _ _ (follow_meas _)) (line_meas ..) (extremal h₀ hv true)

theorem pool_loss (h₀ : v 0 = true) (hv : v n = true)
    (hj : tally v (n+1) = j) (a b : Bool) :
    load pool (loss pool v (n+1) a b) ≤ error j := by
  rw [equalize pool_past hv,error_eq]
  exact value_max pool_past h₀ hv hj

end
end Tidal.Balance
