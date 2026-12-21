import Tidal.Balance.Maximum

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

/-- For p=0 this is phase itself. For p=1 it is the distance to 1
after prepending a digit 1. -/
def coord (p t : ℝ) := t/(1+p*t)
def slice (p r : ℝ) := {t | coord p t < r}
def clipped (p r : ℝ) := (slice p r).indicator (ray p)

variable {x r p h : ℝ} {A : Set ℝ}

theorem coord_zero (x : ℝ) : coord 0 x = x := by simp [coord]

theorem coord_one (hx : 0 < x) : coord 1 x = 1-1/(1+x) := by
  simp only [coord,one_mul]
  field_simp
  ring

theorem slice_zero (r : ℝ) : slice 0 r = Iio r := by
  ext
  simp [slice,coord_zero]

theorem ray_zero : ray 0 = flat := by ext; simp [ray,flat]
theorem ray_one : ray 1 = row 1 := by ext; simp [ray,row]

theorem slice_meas (p r : ℝ) : MeasurableSet (slice p r) :=
  measurableSet_lt (by unfold coord; fun_prop) measurable_const

theorem clip_law (hp : p ∈ I) (r : ℝ) : Law (clipped p r) :=
  (ray_law hp).marked _ (slice_meas ..)

theorem clip_load (hp : p ∈ I) (hA : MeasurableSet A) (r : ℝ) :
    load (ray p) (prepend true A ∩ slice p r) = load (lift (clipped p r)) A := by
  rw [← transfer (clip_law hp _) hA,load,load,clipped,setIntegral_indicator (slice_meas ..)]

theorem clip_sum (hp : p ∈ I) (hx : x ∈ J) (r : ℝ) :
    HasSum (fun i : ℕ => if 1/(start x+p+i) < r then 1/(start x+p+i)^2 else 0)
      (lift (clipped p r) x) := by
  have hs : 1 < start x := by linarith [(start_range hx).1]
  have := hp.1
  convert! (clip_law hp r).sum hs.le using 1
  ext i
  have he : 1/(start x+i) ∈ slice p r ↔ 1/(start x+p+i) < r := by
    have hi : coord p (1/(start x+i)) = 1/(start x+p+i) := by
      unfold coord
      field_simp
      ring
    exact show coord p (1/(start x+i)) < r ↔ _ by rw [hi]
  unfold clipped
  by_cases h : 1/(start x+p+i) < r
  · rw [if_pos h,indicator_of_mem (he.mpr h),ray]
    field_simp
    ring
  rw [if_neg h,indicator_of_notMem (mt he.mp h),mul_zero]

theorem clip_index (hp : p ∈ I) (hx : x ∈ J) (hr : 0 < r) :
    ∃ k : ℕ, 1/(start x+p+k) < r ∧
      (k = 0 ∨ start x+p+k ≤ 1/r+1) ∧
      lift (clipped p r) x = squares (start x+p+k) := by
  let H := start x+p
  have hh : 2 ≤ H := by unfold H; linarith [(start_range hx).1,hp.1]
  have he : ∃ k : ℕ, 1/(H+k) < r := by
    obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
    exact ⟨k,(one_div_lt (by positivity) hr).mpr (by linarith)⟩
  let k := Nat.find he
  have ht : 1/(H+k) < r := Nat.find_spec he
  refine ⟨k,ht,?_,?_⟩
  · by_cases hk : k = 0
    · exact .inl hk
    have hh' : r ≤ 1/(H+↑(k-1)) := le_of_not_gt (Nat.find_min he
      (show k-1 < k by omega))
    have hi := one_div_le_one_div_of_le hr hh'
    rw [one_div_one_div,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hi
    right
    change H+k ≤ _
    linarith
  let F (i : ℕ) := if 1/(H+i) < r then 1/(H+i)^2 else 0
  have hf : ∑ i ∈ Finset.range k, F i = 0 :=
    Finset.sum_eq_zero (fun i hi => if_neg (Nat.find_min he (Finset.mem_range.mp hi)))
  have hi : HasSum (fun i => F (i+k)) (squares (H+k)) := by
    convert! squares_sum (show 1 ≤ H+k by linarith [Nat.cast_nonneg (α := ℝ) k]) using 1
    ext i
    have ha : 1/(H+↑(i+k)) < r :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr; omega)) ht
    unfold F
    rw [if_pos ha,Nat.cast_add]
    ring
  exact (clip_sum hp hx r).unique (by simpa only [hf,zero_add] using hi.sum_range_add)

theorem clip_lower (hp : p ∈ I) (hx : x ∈ J) (hr : 0 < r)
    (ht : r*(2.0+p) ≤ 1) : r/(1+r) ≤ lift (clipped p r) x := by
  obtain ⟨k,_,hk,he⟩ := clip_index hp hx hr
  have hu : 2 ≤ start x+p+k := by linarith [(start_range hx).1,hp.1,Nat.cast_nonneg (α := ℝ) k]
  rw [he]
  refine le_trans ?_ (coarse hu).1
  have : 0 < start x+p+k-0.44 := by linarith
  rw [div_le_div_iff₀ (by positivity) this]
  rcases hk with rfl|hh
  · push_cast
    nlinarith [(start_range hx).2]
  rw [← sub_le_iff_le_add,le_div_iff₀ hr] at hh
  linarith

theorem low_mass (hp : p ∈ I) (hA : MeasurableSet A) (hr : 0 < r)
    (ht : r*(2.0+p) ≤ 1) :
    r/(1+r)*phase.real A ≤ load (ray p) (prepend true A ∩ slice p r) := by
  rw [clip_load hp hA]
  exact (clip_law hp _).lift.lower hA (fun _ hx _ => clip_lower hp hx hr ht)

end
end Tidal.Balance
