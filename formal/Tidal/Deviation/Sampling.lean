import Tidal.Deviation.Stable

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Matched lists are increasing subsequences. On any block where the
total displacement does not increase both samples are consecutive.
Charging a whole block to each increase also handles adversarial gaps. -/

def offset (f : ℕ → ℕ) (i : ℕ) : ℝ := (f i:ℝ)-i
def starts (L : ℕ) (f : ℕ → ℕ) (i : ℕ) := f (i*L)
def sample (F : Pair → ℝ) (f g : ℕ → ℕ) (p : Pair) (i : ℕ) :=
  F (moves (f i) (g i) p)
def total (F : Pair → ℝ) (f g : ℕ → ℕ) (p : Pair) (n : ℕ) :=
  ∑ i ∈ Finset.range n, sample F f g p i

variable {f g : ℕ → ℕ} {F : Pair → ℝ} {L m n N : ℕ} {δ : ℝ} {p : Pair}

theorem advance (hf : StrictMono f) (a b : ℕ) : f a + b ≤ f (a+b) := by
  induction b with
  | zero => exact le_rfl
  | succ b ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self _)))

theorem spaced (hf : StrictMono f) (L : ℕ) : Spaced L (starts L f) := by
  intro i j hij
  apply (advance hf _ _).trans
  apply hf.monotone
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij)

theorem offset_mono (hf : StrictMono f) : Monotone (offset f) := by
  intro i j hj
  have h : (f i:ℝ)+j ≤ f j+i := by
    have := advance hf i (j-i)
    rw [Nat.add_sub_of_le hj] at this
    exact_mod_cast (show f i+j ≤ f j+i by omega)
  unfold offset
  linarith

theorem offset_nonneg (hf : StrictMono f) (i : ℕ) : 0 ≤ offset f i :=
  sub_nonneg.mpr (by exact_mod_cast (show i ≤ f i from hf.id_le i))

theorem contiguous (hf : StrictMono f) (h : f (m+L) = f m+L) {i : ℕ} (hi : i ≤ L) :
    f (m+i) = i+f m := by
  have h1 := advance hf m i
  have h2 := advance hf (m+i) (L-i)
  rw [Nat.add_assoc,Nat.add_sub_of_le hi] at h2
  omega

theorem charge (hf : StrictMono f) (h : f (m+L) ≠ f m+L) :
    1 ≤ offset f (m+L)-offset f m := by
  have hv : (f m:ℝ)+L+1 ≤ f (m+L) := by
    exact_mod_cast (show f m+L+1 ≤ f (m+L) by have := advance hf m L; omega)
  unfold offset
  push_cast
  linarith

theorem Test.trivial (h : Test F) (f g : ℕ → ℕ) (p : Pair) (a L : ℕ) :
    |∑ i ∈ Finset.range L, sample F f g p (a+i)| ≤ L := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [sample] using Finset.sum_le_sum (s := Finset.range L)
    (fun i _ => h.bound (moves (f (a+i)) (g (a+i)) p))

theorem Test.one (h : Test F) (hf : StrictMono f) (hg : StrictMono g)
    (hp : Valid p) (hd : 0 < δ) (m L : ℕ) :
    |∑ i ∈ Finset.range L, sample F f g p (m+i)| ≤
      δ*L + L*((if moves (f m) (g m) p ∈ bad F δ L then 1 else 0) +
        (offset f (m+L)-offset f m)+(offset g (m+L)-offset g m)) := by
  have h1 := sub_nonneg.mpr (offset_mono hf (Nat.le_add_right m L))
  have h2 := sub_nonneg.mpr (offset_mono hg (Nat.le_add_right m L))
  have ht := h.trivial f g p m L
  split
  next =>
    exact ht.trans (le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  next hu =>
    by_cases h0 : f (m+L) = f m+L ∧ g (m+L) = g m+L
    · have he : (∑ i ∈ Finset.range L, sample F f g p (m+i)) =
          diagSum F (moves (f m) (g m) p) L := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hc := (Finset.mem_range.mp hi).le
        rw [sample,contiguous hf h0.1 hc,contiguous hg h0.2 hc,moves_add]
      rw [he]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      by_contra! hb
      exact hu ((mem_marked (hp.moves ..)).mpr
        ⟨_,hp.moves ..,⟨fun _ _ => rfl,fun _ _ => rfl⟩,hb⟩)
    apply ht.trans
    refine le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) ?_)
    rcases not_and_or.mp h0 with h'|h'
    · linarith only [h2,charge hf h']
    linarith only [h1,charge hg h']

theorem Test.full (h : Test F) (hf : StrictMono f) (hg : StrictMono g)
    (hp : Valid p) (hd : 0 < δ) (L n : ℕ) :
    |total F f g p (n*L)| ≤ δ*(n*L : ℕ)+L*
      (((badStarts (bad F δ L) (starts L f) (starts L g) p n).card:ℝ) +
        offset f (n*L)+offset g (n*L)) := by
  induction n with
  | zero =>
    simp only [total,Nat.zero_mul,Finset.range_zero,Finset.sum_empty,abs_zero,Nat.cast_zero,mul_zero,
      zero_add]
    have := offset_nonneg hf 0
    have := offset_nonneg hg 0
    positivity
  | succ n ih =>
    let P (i : ℕ) := moves (starts L f i) (starts L g i) p ∈ bad F δ L
    have he (r : ℕ) : ((badStarts (bad F δ L) (starts L f) (starts L g) p r).card:ℝ) =
        ∑ i ∈ Finset.range r, if P i then (1:ℝ) else 0 := (Finset.sum_boole ..).symm
    rw [he,Finset.sum_range_succ,Nat.succ_mul,total,Finset.sum_range_add]
    rw [he,total] at ih
    refine (abs_add_le ..).trans ?_
    have hh := add_le_add ih (h.one hf hg hp hd (n*L) L)
    unfold P starts at hh ⊢
    push_cast at hh ⊢
    linarith only [hh]

theorem Test.compare (h : Test F) (hf : StrictMono f) (hg : StrictMono g) (hp : Valid p)
    (hd : 0 < δ) (hL : 0 < L) (m : ℕ)
    (hb : p ∉ many (bad F δ L) (starts L f) (starts L g) δ (m/L)) :
    |total F f g p m| ≤ 2*δ*m + L*(offset f m+offset g m+1) := by
  let n := m/L
  have hn : n*L ≤ m := Nat.div_mul_le_self ..
  have hl : m-n*L ≤ L := by
    have := Nat.lt_mul_div_succ m hL
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm] at this
    unfold n
    omega
  have he : total F f g p m = total F f g p (n*L)+
      ∑ i ∈ Finset.range (m-n*L), sample F f g p (n*L+i) := by
    rw [total,total,← Finset.sum_range_add,Nat.add_sub_of_le hn]
  have h1 : ((badStarts (bad F δ L) (starts L f) (starts L g) p n).card:ℝ) ≤ δ*n :=
    (lt_of_not_ge hb).le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1
    (offset_mono hf hn)) (offset_mono hg hn)) (Nat.cast_nonneg (α := ℝ) L)
  have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) hd.le
  have h4 := h.full hf hg hp hd L n
  have h5 := (h.trivial f g p (n*L) (m-n*L)).trans (Nat.cast_le.mpr hl)
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [Nat.cast_mul] at h3 h4
  linarith only [h2,h3,h4,h5]

def excess (F : Pair → ℝ) (δ : ℝ) (L : ℕ) (f g : ℕ → ℕ) (m : ℕ) :=
  {p | 2*δ*m+L*(offset f m+offset g m+1) < |total F f g p m|}

theorem Test.measurable_total (h : Test F) (f g : ℕ → ℕ) (m : ℕ) :
    Measurable fun p => total F f g p m :=
  Finset.measurable_fun_sum _ fun _ _ => h.meas.comp (measurable_moves ..)

theorem Test.fixed (h : Test F) (hd : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ f g : ℕ → ℕ, StrictMono f → StrictMono g → ∀ m : ℕ,
      area (excess F δ L f g m) ≤ ENNReal.ofReal (exp (1-m/L)) := by
  obtain ⟨L,hL,hb⟩ := h.blocks hd (2/δ)
  refine ⟨L,hL,fun f g hf hg m => ?_⟩
  have ht := many_le (known_marked ..) (spaced hf L) (spaced hg L) hd hb (m/L)
  apply le_trans (b := area (many (bad F δ L) (starts L f) (starts L g) δ (m/L)))
  · apply measure_mono_ae
    filter_upwards [valid_ae] with p hp hv
    exact Classical.byContradiction fun hn => (h.compare hf hg hp hd hL m hn).not_gt hv
  refine ht.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  have hh : (m:ℝ) < L*(((m/L:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hL
  field_simp
  linarith

def dev (F : Pair → ℝ) (δ : ℝ) (m : ℕ) := {p | δ*m < |diagSum F p m|}

theorem Test.meas_dev (h : Test F) (δ : ℝ) (m : ℕ) : MeasurableSet (dev F δ m) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (h.measurable_total id id m))

theorem Test.exponential (h : Test F) (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ m in atTop, area (dev F δ m) ≤ ENNReal.ofReal (exp (-c*m)) := by
  obtain ⟨L,hL,hf⟩ := h.fixed (by positivity : 0 < δ/4)
  refine ⟨1/(2*L),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*L/δ)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(L:ℝ)))] with m hm hm'
  refine le_trans ?_ ((hf id id strictMono_id strictMono_id m).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
  · apply measure_mono
    intro p hp
    change δ*m < |total F id id p m| at hp
    refine lt_of_le_of_lt ?_ hp
    dsimp [offset]
    linarith only [(div_le_iff₀ hd).mp hm]
  field_simp
  linarith

end
end Tidal.Deviation
