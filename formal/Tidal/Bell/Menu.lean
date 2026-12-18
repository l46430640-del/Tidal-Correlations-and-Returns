import Tidal.Bell.Snapshot

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

variable {x y A C d : ℝ} {R n a : ℕ} {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut}

def panel (x : ℝ) (a : ℕ) {n : ℕ} (f : Fin (n+1) → ℤ × ℤ) : Tape a n :=
  ⟨fun t => bits x t,fun t => digit x t,
    fun t j => if t.val = a then f j else 0⟩

def shown (R n : ℕ) (r : ℝ) (j : Fin (n+1)) := Grid.display R j.val r

theorem finite_shown (R n : ℕ) :
    (shown R n '' Ioo (0:ℝ) 1).Finite := by
  let U (j : Fin (n+1)) := Icc (0:ℤ) ⌊(R:ℝ)^j.val+1⌋
  have h (j : Fin (n+1)) : (U j ×ˢ U j).Finite :=
    (Set.finite_Icc ..).prod (Set.finite_Icc ..)
  refine (Set.Finite.pi' h).subset ?_
  rintro _ ⟨r,hr,rfl⟩ j
  have hp : 0 ≤ (R:ℝ)^j.val*r := mul_nonneg (by positivity) hr.1.le
  have hq := mul_le_of_le_one_right (by positivity : 0 ≤ (R:ℝ)^j.val) hr.2.le
  exact ⟨⟨Int.floor_nonneg.mpr hp,Int.floor_mono (by linarith only [hq])⟩,
    ⟨Int.floor_nonneg.mpr (by linarith only [hp]),Int.floor_mono (by linarith only [hq])⟩⟩

/-- On a given prefix the menu of answers at a fixed round is
finite, regardless of the program applied to the displays. -/
theorem menu (P : LocalRule) (R a n : ℕ) (x : ℝ) :
    ∃ K, ∀ r ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, ∀ z : ℕ × ℕ,
      P a n (panel x a (shown R n r)) (panel x a (shown R n s)) = some z → z.1 ≤ K := by
  let value (p : (Fin (n+1) → ℤ × ℤ) × (Fin (n+1) → ℤ × ℤ)) :=
    ((P a n (panel x a p.1) (panel x a p.2)).getD (0,0)).1
  have h := finite_shown R n
  obtain ⟨K,hK⟩ := ((h.prod h).image value).bddAbove
  refine ⟨K,fun r hr s hs z hz => ?_⟩
  apply hK
  refine ⟨(shown R n r,shown R n s),⟨⟨_,hr,rfl⟩,⟨_,hs,rfl⟩⟩,?_⟩
  simp only [value,hz,Option.getD_some]

structure Tracked (A C d x : ℝ) (X : ℝ → ℂ) (i : ℕ → Scan.Cut) : Prop where
  bits : Scan.word X i = Letter.bits x
  lengths : Scan.lengths X i = digit x
  inside : ∀ a, Scan.phase X a ∈ Ioo (0:ℝ) 1
  samples : ∀ a, Alert.Value A C d 0 1 x a (Scan.phase X a)

theorem tracked {g : Weaver.Metric} {b : Logbook A C x} {f : Axes b}
    (h : Readings g f) (i : ℕ → Scan.Cut)
    (hv : ∀ a, Alert.Value A C d 0 1 x a (Scan.phase (f.signal g) a)) :
    Tracked A C d x (f.signal g) i := by
  refine ⟨(h.bits i).trans b.word_eq,(h.digits i).trans b.digits,fun a => ?_,hv⟩
  rw [Scan.phase,h.stamps,Logbook.stamp]
  exact (Ranks.decoded ((h.crossings _ (b.beat_in a)).1.mpr ⟨a,rfl⟩).2).1

theorem Tracked.view (hy : Tracked A C d y Y j) (he : ∀ t ≤ a, Alert.row x t = Alert.row y t)
    (R : ℕ) (Z : ℝ) :
    snapshot R a Z Y j = panel x a (shown R (Grid.places R Z) (Scan.phase Y a)) := by
  unfold snapshot panel
  rw [hy.bits,hy.lengths]
  congr 1
  · exact funext fun t => congrArg Prod.fst (he t (Nat.le_of_lt_succ t.isLt)) |>.symm
  · exact funext fun t => congrArg Prod.snd (he t t.isLt.le) |>.symm

theorem Tracked.pair (hx : Tracked A C d x X i) (hy : Tracked A C d y Y j)
    (he : ∀ t ≤ a, Alert.row x t = Alert.row y t) (P : LocalRule) (R : ℕ) (p : ℕ → ℝ) :
    current R p P X Y i j a =
      P a _ (panel x a (shown R (Grid.places R (p a)) (Scan.phase X a)))
        (panel x a (shown R (Grid.places R (p a)) (Scan.phase Y a))) := by
  rw [current,hx.view (fun _ _ => rfl),hy.view he]

end
end Tidal.Bell
