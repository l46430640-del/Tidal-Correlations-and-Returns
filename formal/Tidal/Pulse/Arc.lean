import Tidal.Matrix.Intersect
import Tidal.Matrix.Far
import Tidal.Matrix.Invariant
import Tidal.Duration.Schedule

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Use consecutive turning points as the edges of a sweep. A sweep
has exactly one zero and the launch sweep may omit the incoming leg. -/

def crest (a : Train) (i : ℕ) := Classical.choose (a.chain i).turn.exists
def beginAt (a : Train) (i : ℕ) := if i = 0 then a.z 0 else crest a (i-1)
def arc (a : Train) (i : ℕ) := Icc (beginAt a i) (crest a i)
def leg (a : Train) (i : ℕ) := Icc (a.z i) (a.z (i+1))
def dir (a : Train) (i : ℕ) := if 0 < a.o.p (a.z i) then (1:ℝ) else -1

variable {a : Train} {i j : ℕ} {t u C : ℝ}

theorem top (a : Train) (i : ℕ) :
    crest a i ∈ Ioo (a.z i) (a.z (i+1)) ∧ a.o.p (crest a i) = 0 :=
  Classical.choose_spec (a.chain i).turn.exists

theorem zeroes (a : Train) : StrictMono a.z :=
  strictMono_nat_of_lt_succ fun i => (a.chain i).ordered

theorem begin_succ (a : Train) (i : ℕ) : beginAt a (i+1) = crest a i := by simp [beginAt]
theorem left (a : Train) (i : ℕ) : a.z (i-1) ≤ beginAt a i ∧ beginAt a i ≤ a.z i := by
  cases i with
  | zero => simp [beginAt]
  | succ i => rw [begin_succ]; exact ⟨(top a i).1.1.le,(top a i).1.2.le⟩

theorem contains (a : Train) (i : ℕ) : a.z i ∈ arc a i :=
  ⟨(left a i).2,(top a i).1.1.le⟩

theorem arc_slot (ht : t ∈ arc a i) : t ∈ Duration.slot a i :=
  ⟨(left a i).1.trans ht.1,ht.2.trans (top a i).1.2.le⟩

theorem active (ht : t ∈ arc a i) : a.o.a ≤ t :=
  (a.starts _).trans (arc_slot ht).1

theorem arc_order (hi : i < j) (ht : t ∈ arc a i) (hu : u ∈ arc a j) : t ≤ u := by
  rcases (show i+1 ≤ j from hi).eq_or_lt with h|h
  · subst j
    exact ht.2.trans ((begin_succ a i).ge.trans hu.1)
  exact (arc_slot ht).2.trans (((zeroes a).monotone (by omega : i+1 ≤ j-1)).trans (arc_slot hu).1)

theorem legs (ht : t ∈ arc a i) : t ∈ leg a (i-1) ∨ t ∈ leg a i := by
  by_cases hh : a.z i ≤ t
  · exact Or.inr ⟨hh,(arc_slot ht).2⟩
  exact .inl ⟨(arc_slot ht).1,(le_of_not_ge hh).trans
    ((zeroes a).monotone (by omega : i ≤ i-1+1))⟩

theorem orientation (a : Train) (i : ℕ) :
    (dir a i = 1 ∨ dir a i = -1) ∧ dir a i*a.o.p (a.z i) = a.v i ∧
      dir a i*a.o.p (a.z (i+1)) = -a.v (i+1) := by
  unfold dir Train.v
  rcases mul_neg_iff.mp (a.chain i).reversal with ⟨hp,hq⟩|⟨hp,hq⟩
  · simp [hp,abs_of_pos hp,abs_of_neg hq]
  simp [hp.not_gt,abs_of_neg hp,abs_of_pos hq]

theorem flip (a : Train) (i : ℕ) : dir a (i+1) = -dir a i := by
  apply mul_right_cancel₀ (a.o.simple (a.starts _) (a.chain (i+1)).left)
  rw [(orientation a (i+1)).2.1,neg_mul,(orientation a i).2.2,neg_neg]

theorem along (ht : t ∈ leg a i) : dir a i*a.o.s t = |a.o.s t| := by
  have hp := (a.chain i).sign _ ht
  rcases mul_neg_iff.mp (a.chain i).reversal with ⟨h,_⟩|⟨h,_⟩
  · simp [dir,h,abs_of_nonneg (nonneg_of_mul_nonneg_right hp h)]
  simp [dir,h.not_gt,abs_of_nonpos (nonpos_of_mul_nonneg_right hp h)]

theorem cover (ht : a.z 0 ≤ t) : ∃ i, t ∈ arc a i := by
  have he : ∃ i, t ≤ crest a i := by
    obtain ⟨i,hi⟩ := ((Orbit.sequence_atTop a.chain).eventually (eventually_ge_atTop t)).exists
    exact ⟨i,hi.trans (top a i).1.1.le⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa [beginAt] using ht
  | succ i =>
    rw [begin_succ]
    exact (not_le.mp (Nat.find_min he (show i < Nat.find he by omega))).le

theorem oriented (a : Train) (i : ℕ) :
    StrictAntiOn (fun t => dir a i*a.o.p t) (leg a i) := by
  intro t ht u hu htu
  have he := (a.chain i).falling ht hu htu
  have hd : a.o.p (a.z i) = a.v i * dir a i := by
    rw [← (orientation a i).2.1]
    rcases (orientation a i).1 with h|h <;> simp [h]
  simp only [hd,mul_assoc] at he
  exact lt_of_mul_lt_mul_left he (a.vpos i).le

theorem speed (ht : t ∈ arc a i) : 0 ≤ dir a i*a.o.p t := by
  by_cases hh : a.z i ≤ t
  · have he := (oriented a i).antitoneOn ⟨hh,(arc_slot ht).2⟩ (Ioo_subset_Icc_self (top a i).1) ht.2
    simpa only [(top a i).2,mul_zero] using he
  cases i with
  | zero => exact (hh (by simpa [arc,beginAt] using ht.1)).elim
  | succ i =>
    rw [arc,begin_succ] at ht
    have he := (oriented a i).antitoneOn (Ioo_subset_Icc_self (top a i).1)
      ⟨(top a i).1.1.le.trans ht.1,(le_of_not_ge hh)⟩ ht.1
    simpa only [flip,neg_mul,neg_nonneg,(top a i).2,mul_zero] using he

theorem rise (a : Train) (i : ℕ) :
    MonotoneOn (fun t => dir a i*a.o.s t) (arc a i) :=
  increasing fun _ ht => ⟨_,((a.o.flow _ (active ht)).hs.const_mul _),speed ht⟩

theorem crest_high (h : a.Late C (3/2)) (i : ℕ) : a.T i/2 ≤ |a.o.s (crest a i)| := by
  obtain ⟨ht,_,hb,_⟩ := h.sizes i
  obtain ⟨t,ht,hu⟩ := (a.tall (by linarith) (h.speed i) hb).2
  rw [← along (Ioo_subset_Icc_self (top a i).1 : crest a i ∈ leg a i)]
  rw [← along (Ioo_subset_Icc_self ht : t ∈ leg a i)] at hu
  refine hu.trans ?_
  rcases le_total t (crest a i) with hh|hh
  · exact rise a i ⟨(left a i).2.trans ht.1.le,hh⟩
      ⟨(left a i).2.trans (top a i).1.1.le,le_rfl⟩ hh
  have he : crest a i ∈ arc a (i+1) := by
    rw [arc,begin_succ]
    exact ⟨le_rfl,(top a i).1.2.le.trans (top a (i+1)).1.1.le⟩
  have hf := rise a (i+1) he ⟨(begin_succ a i).le.trans hh,ht.2.le.trans (top a (i+1)).1.1.le⟩ hh
  simpa only [flip,neg_mul,neg_le_neg_iff] using hf

theorem inner (ht : t ∈ arc a i) (hu : u ∈ uIcc (a.z i) t) :
    u ∈ arc a i ∧ |a.o.s u| ≤ |a.o.s t| := by
  have h := contains a i
  have hu' : u ∈ arc a i := uIcc_subset_Icc h ht hu
  have hid (x : ℝ) : |dir a i*x| = |x| := by rcases (orientation a i).1 with hh|hh <;> simp [hh]
  refine ⟨hu',?_⟩
  rcases le_total (a.z i) t with e|e
  · rw [uIcc_of_le e] at hu
    have hm := abs_le_max_abs_abs (rise a i h hu' hu.1) (rise a i hu' ht hu.2)
    simpa only [hid,(a.chain i).left,abs_zero,max_eq_right (abs_nonneg (a.o.s t))] using hm
  rw [uIcc_of_ge e] at hu
  have hm := abs_le_max_abs_abs (rise a i ht hu' hu.1) (rise a i hu' h hu.2)
  simpa only [hid,(a.chain i).left,abs_zero,max_eq_left (abs_nonneg (a.o.s t))] using hm

end
end Tidal.Pulse
