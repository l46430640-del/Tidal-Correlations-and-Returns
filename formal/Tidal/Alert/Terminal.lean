import Tidal.Alert.Endpoints

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter (bits)

variable {x y z r M : ℝ} {n i : ℕ}

/-- A bit need not carry its following length. The last comparison
is just with the median, even when a reciprocal is close to an integer. -/
def through (x y : ℝ) (n : ℕ) :=
  ∀ i ≤ n, bits x i = bits y i ∧ (i < n → digit x i = digit y i)

def terminal (p r : ℝ) (n : ℕ) :=
  0 < p-r ∧ p+r < 1 ∧ through (p-r) (p+r) n

theorem through.symm (h : through x y n) : through y x n :=
  fun i hi => ⟨(h i hi).1.symm,fun ht => ((h i hi).2 ht).symm⟩

theorem through.trans (h : through x y n) (g : through y z n) : through x z n :=
  fun i hi => ⟨(h i hi).1.trans (g i hi).1,fun ht => ((h i hi).2 ht).trans ((g i hi).2 ht)⟩

theorem through.between (h : through x y n) (hx : 0 ≤ x) (hy : y < 1) (hz : z ∈ Icc x y) :
    through x z n := by
  induction n generalizing x y z with
  | zero =>
    intro i hi
    have hb : bit x = bit y := (h 0 le_rfl).1
    rw [Nat.eq_zero_of_le_zero hi]
    refine ⟨?_,by omega⟩
    change bit x = bit z
    simp only [bit,decide_eq_decide] at hb ⊢
    exact ⟨fun h => hz.2.trans_lt (hb.mp h),hz.1.trans_lt⟩
  | succ n ih =>
    have hh := h 0 (Nat.zero_le _)
    obtain ⟨h₁,h₂⟩ := inner hx hy hz (Prod.ext hh.1 (hh.2 (by omega)))
    have hu : through (gaussMap x) (gaussMap y) n := by
      intro i hi
      simpa only [Echo.next_bit,Echo.next_digit,Nat.succ_lt_succ_iff] using
        h (i+1) (Nat.succ_le_succ hi)
    have ht := hu.trans (ih hu.symm (Int.fract_nonneg _) (Int.fract_lt_one _) h₂)
    rintro (_|i) hi
    · exact ⟨congrArg Prod.fst h₁,fun _ => congrArg Prod.snd h₁⟩
    simpa only [Echo.next_bit,Echo.next_digit,Nat.succ_lt_succ_iff] using
      ht i (Nat.le_of_succ_le_succ hi)

theorem terminal_iff (hr : 0 ≤ r) :
    terminal x r n ↔ ∀ z, |z-x| ≤ r → z ∈ Ioo (0:ℝ) 1 ∧ through x z n := by
  constructor
  · rintro ⟨hx,hy,he⟩ z hz
    have h : z ∈ Icc (x-r) (x+r) := by rw [abs_le] at hz; constructor <;> linarith
    have hc := he.between hx.le hy (show x ∈ Icc (x-r) (x+r) by constructor <;> linarith)
    exact ⟨⟨hx.trans_le h.1,h.2.trans_lt hy⟩,hc.symm.trans (he.between hx.le hy h)⟩
  intro h
  have hl := h (x-r) (by rw [abs_le]; constructor <;> linarith)
  have hu := h (x+r) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨hl.1.1,hu.1.2,hl.2.symm.trans hu.2⟩

theorem certain.terminal (h : certain x r n) : terminal x r n :=
  ⟨h.1,h.2.1,fun i hi => ⟨congrArg Prod.fst (h.2.2 i hi),fun _ =>
    congrArg Prod.snd (h.2.2 i hi)⟩⟩

theorem terminal.before (h : terminal x r n) (hi : i < n) : certain x r i :=
  ⟨h.1,h.2.1,fun _ hj => Prod.ext (h.2.2 _ (hj.trans hi.le)).1
    ((h.2.2 _ (hj.trans hi.le)).2 (hj.trans_lt hi))⟩

theorem terminal.finite (h : terminal x (4*exp (-M)) n) : n ≤ 2*⌈M⌉₊ := by
  by_contra! he
  have ht := Alert.finite (by positivity) (h.before he)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
  linarith only [ht,Nat.le_ceil M,log_pos (by norm_num : (1:ℝ) < 4),
    mul_le_mul_of_nonneg_left Entropy.log_bounds.1 (Nat.cast_nonneg (α := ℝ) ⌈M⌉₊)]

theorem terminal.of_bound {p : ℝ} (hp : |p-x| ≤ r)
    (h : ∀ z, |z-x| ≤ 2*r → z ∈ Ioo (0:ℝ) 1 ∧ through z x n) :
    terminal p r n := by
  have hr := (abs_nonneg _).trans hp
  refine (terminal_iff hr).mpr ?_
  intro z hz
  have hu := h z (by linarith only [hz,hp,abs_sub_le z p x])
  have hv := h p (by linarith only [hr,hp])
  exact ⟨hu.1,hv.2.trans hu.2.symm⟩

/-- Once the length split is certified, the bit split can be
accepted even if the length starting at the last bit is still unknown. -/
def resolved (x y r : ℝ) (j : ℕ) :=
  terminal x r j ∧ terminal y r j ∧ split Prod.fst x y j

theorem Found.resolved (h : Found Prod.fst x y r n) : resolved x y r n :=
  ⟨h.1.terminal,h.2.1.terminal,h.2.2⟩

theorem stable_bit {p q : ℝ} (hx : through x p n) (hy : through y q n) :
    split Prod.fst x y n ↔ split Prod.fst p q n := by
  change First (fun i => bits x i ≠ bits y i) n ↔ First (fun i => bits p i ≠ bits q i) n
  simp only [First,(hx _ le_rfl).1,(hy _ le_rfl).1]
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => by rw [(hx _ hi.le).1,(hy _ hi.le).1]

theorem resolved.stable (h : resolved x y r n) {p q : ℝ} (hp : |p-x| ≤ r) (hq : |q-y| ≤ r) :
    split Prod.fst p q n := by
  have hr := (abs_nonneg _).trans hp
  exact (stable_bit (((terminal_iff hr).mp h.1 p hp).2)
    (((terminal_iff hr).mp h.2.1 q hq).2)).mp h.2.2

theorem resolved.prove {p q : ℝ} (hx : terminal x r n) (hy : terminal y r n)
    (hp : |x-p| ≤ r) (hq : |y-q| ≤ r) (hs : split Prod.fst p q n) :
    resolved x y r n := by
  have hr := (abs_nonneg _).trans hp
  rw [abs_sub_comm] at hp hq
  exact ⟨hx,hy,(stable_bit (((terminal_iff hr).mp hx p hp).2)
    (((terminal_iff hr).mp hy q hq).2)).mpr hs⟩

end
end Tidal.Alert
