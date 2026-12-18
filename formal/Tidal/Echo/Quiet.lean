import Tidal.Echo.Prefix
import Tidal.Echo.Isolated
import Tidal.Echo.Tails
import Tidal.Echo.Rule

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Letter (bits)
variable {x y z : ℝ} {E : Set ℝ} {a : ℕ}

theorem Joins.digits_eq (h : Joins x y) : ∀ᶠ i in atTop, digit x i = digit y i := by
  filter_upwards [h.stays] with i hi
  simp only [digit,hi]

theorem joins (hx : Point x) (hy : Point y) (h : ∀ᶠ i in atTop, digit x i = digit y i) :
    Joins x y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  exact ⟨n,after hx hy hn⟩

def changes (u v : ℕ → ℕ) (n : ℕ) := (Finset.range n).filter (fun i => u i ≠ v i)

def Unseen (b : ℕ → ℕ) (U V : ℕ → Bool) (D E : ℕ → ℕ) :=
  ∀ n, U n = V n ∧ (D n ≤ E n+1 ∧ E n ≤ D n+1) ∧ (changes D E n).card ≤ b n

def Quiet (b : ℕ → ℕ) (x y : ℝ) := Unseen b (bits x) (bits y) (digit x) (digit y)

variable {b : ℕ → ℕ}

theorem Quiet.add (h : Quiet b x y) (k : ℕ) (hk : ∀ i ≥ k, digit x i = digit y i)
    (ha : k < a) (hb : ∀ i ≥ a, k+1 ≤ b i) (he : Pulse a 0 y z) : Quiet b x z := by
  have hh : ∀ i, i ≠ a → digit y i = digit z i := he.2.1
  intro n
  refine ⟨(h n).1.trans (by_contra fun e => by have := (he.2.2 n).mp e; omega),?_,?_⟩
  · by_cases h' : n = a
    · rw [h',hk _ ha.le]
      have he' : digit y a + 1 = digit z a ∨ digit z a + 1 = digit y a := he.1
      omega
    rw [← hh _ h']
    exact (h n).2.1
  rcases le_total n a with h'|h'
  · have hs : changes (digit x) (digit z) n ⊆ changes (digit x) (digit y) n := by
      intro i hi
      obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi,by rwa [hh _ ((Finset.mem_range.mp hi).trans_le h').ne]⟩
    exact (Finset.card_le_card hs).trans (h n).2.2
  have hs : changes (digit x) (digit z) n ⊆ insert a (Finset.range k) := by
    intro i hi
    rcases eq_or_ne i a with rfl|hne
    · simp
    have hl : i < k := by
      by_contra! hu
      exact (Finset.mem_filter.mp hi).2 ((hk i hu).trans (hh _ hne))
    simp [hl]
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simpa using hb n h'))

variable {f : ℝ → ℝ}

def Cluster (E : Set ℝ) (f : ℝ → ℝ) (b : ℕ → ℕ) (x : ℝ) :=
  {y ∈ E | Joins (f x) (f y) ∧ Quiet b (f x) (f y)}

theorem branching (hm : x ∈ E) (hf : ∀ y ∈ E, Point (f y)) (hx : Freedom E f x)
    (hb : Tendsto b atTop atTop) : Preperfect (Ici x ∩ Cluster E f b x) := by
  refine preperfect_iff_nhds.mpr ?_
  rintro y ⟨hxy,hy,hj,h⟩ U hu
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨k,hk⟩ := eventually_atTop.mp hj.digits_eq
  obtain ⟨N,hb'⟩ := eventually_atTop.mp (hb.eventually (eventually_ge_atTop (k+1)))
  obtain ⟨ε,hε,hz,a,ha,he⟩ := isolated (hx _ hy hj) (max k N) 0 hδ
  have h1 : Joins (f x) (f (y+ε)) := by
    refine joins (hf _ hm) (hf _ hz) ?_
    filter_upwards [eventually_gt_atTop a] with i hi
    exact (hk _ (by omega)).trans (he.2.1 _ (by omega))
  refine ⟨y+ε,⟨hU (Metric.mem_ball.mpr ?_),
    show x ≤ y+ε from le_trans hxy (le_add_of_nonneg_right hε.1.le),hz,h1,
    h.add k hk (by omega) (fun i hi => hb' i (by omega)) he⟩,ne_of_gt (lt_add_of_pos_right _ hε.1)⟩
  rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hε.1]
  exact hε.2

theorem closed_quiet (hc : ContinuousOn f E) (hb : ∀ y ∈ E, Crossover.Base (f y))
    (hk : IsCompact E) (b : ℕ → ℕ) (x : ℝ) :
    IsClosed {y ∈ E | Quiet b x (f y)} := by
  let T : Set E := {y | Quiet b x (f y)}
  have ht : IsClosed T := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro y hy
    change ¬∀ n, _ at hy
    obtain ⟨n,hn⟩ := not_forall.mp hy
    filter_upwards [constant_prefix hc hb y n] with z hz h
    have hh : changes (digit x) (digit (f y)) n = changes (digit x) (digit (f z)) n :=
      Finset.filter_congr fun i hi => by rw [(hz i (Finset.mem_range.mp hi).le).2]
    apply hn
    rw [(hz n le_rfl).1,(hz n le_rfl).2,hh]
    exact h n
  have he : {y ∈ E | Quiet b x (f y)} = Subtype.val '' T :=
    Set.ext fun y => ⟨fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩,by rintro ⟨w,hw,rfl⟩;exact ⟨w.2,hw⟩⟩
  rw [he]
  exact hk.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ ht

end
end Tidal.Echo
