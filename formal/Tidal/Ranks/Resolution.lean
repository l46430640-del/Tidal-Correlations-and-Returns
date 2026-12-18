import Tidal.Crossover.Joint

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! At each entry of a matched list, retain the first r digits of
the *original* tail. Deletions do not change the phase assigned to
that entry. This permits arbitrary errors tending to zero, as well
as tests with a null set of discontinuities. -/

abbrev Window (k : ℕ) := Fin k → Pair
abbrev Grid (k r : ℕ) := Fin k → Fin r → ℕ × ℕ

def frame (k : ℕ) (s : ℕ → Pair) : Window k := fun i => s i
def ideal (k : ℕ) (p : Pair) := readout (frame k) p
def regular {k : ℕ} (v : Window k) := ∀ i, Valid (v i)
def mark {k : ℕ} (r : ℕ) (v : Window k) : Grid k r :=
  fun i j => (digit (v i).1 j, digit (v i).2 j)
def grid (k r : ℕ) (s : ℕ → Pair) := mark r (frame k s)
def width (r : ℕ) := (1/4:ℝ)^(r/2)

variable {k r : ℕ} {p q : Pair} {x y : Window k}

theorem width_pos (r : ℕ) : 0 < width r := by unfold width; positivity
theorem width_zero : Tendsto width atTop (𝓝 0) := gauss_diameter_tendsto_zero

theorem at_moves (hp : Valid p) (a b : ℕ) : Valid (moves a b p) :=
  ⟨hp.1.iter a,hp.2.iter b⟩

theorem regular_ideal (hp : Valid p) (k : ℕ) : regular (ideal k p) :=
  fun i => at_moves hp i i

theorem close {a b : ℝ} (ha : Point a) (hb : Point b)
    (he : ∀ j : Fin r, digit a j = digit b j) : dist a b ≤ width r := by
  rw [Real.dist_eq]
  apply Agree.distance _ ha hb
  intro j hj
  apply PNat.eq
  rw [ha.nat_digit,hb.nat_digit]
  exact he ⟨j,hj⟩

theorem diameter (hx : regular x) (hy : regular y) (he : mark r x = mark r y) :
    dist x y < 2*width r := by
  have hp := width_pos r
  have h : width r < 2*width r := by linarith
  apply (dist_pi_lt_iff (by positivity)).mpr
  intro i
  rw [Prod.dist_eq,max_lt_iff]
  have hu (j) := congrFun (congrFun he i) j
  exact ⟨(close (hx i).1 (hy i).1 (fun j => congrArg Prod.fst (hu j))).trans_lt h,
    (close (hx i).2 (hy i).2 (fun j => congrArg Prod.snd (hu j))).trans_lt h⟩

theorem label (k r : ℕ) : Label (grid k r) k := by
  constructor
  · apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact ((mdigit j).comp (measurable_moves i i).fst).prodMk
      ((mdigit j).comp (measurable_moves i i).snd)
  · intro s t he
    have hh : frame k s = frame k t := funext fun i => he i i.isLt
    rw [grid,grid,hh]
  filter_upwards [valid_inv] with p hp
  filter_upwards [eventually_ge_atTop (k+r)] with n hn q hq he
  funext i j
  have hx := at_moves hp i i
  have hy := at_moves hq i i
  have ha := he.1.shift (m := i.val) (n := r) (by omega)
  have hb := he.2.shift (m := i.val) (n := r) (by omega)
  change (digit (moves i i p).1 j,digit (moves i i p).2 j) =
    (digit (moves i i q).1 j,digit (moves i i q).2 j)
  rw [← hx.1.nat_digit,← hx.2.nat_digit,← hy.1.nat_digit,← hy.2.nat_digit]
  exact Prod.ext (congrArg Subtype.val (ha j j.isLt)) (congrArg Subtype.val (hb j j.isLt))

structure Resolved (p : Pair) : Prop where
  valid : Valid p
  laws : ∀ k r, Frequencies (grid k r) p

theorem resolved : ∀ᵐ p ∂area, Resolved p := by
  filter_upwards [valid_ae,ae_all_iff.mpr fun k => ae_all_iff.mpr fun r => (label k r).frequencies]
    with p hp he using ⟨hp,he⟩

def values (F : Window k → ℝ) (C : ℝ) (v : Grid k r) :=
  insert (-C) {z | ∃ x y : Window k, regular x ∧ mark r x = v ∧ dist y x < width r ∧ z = F y}
def upper (F : Window k → ℝ) (C : ℝ) (v : Grid k r) := sSup (values F C v)

variable {F : Window k → ℝ} {C : ℝ} {v : Grid k r}

theorem nonempty : (values F C v).Nonempty := ⟨_,mem_insert ..⟩

theorem bound (hf : ∀ z, |F z| ≤ C) : C ∈ upperBounds (values F C v) := by
  have hp := (abs_nonneg _).trans (hf 0)
  rintro _ (h|⟨x,y,_,_,_,rfl⟩)
  · exact h.le.trans (neg_le_self hp)
  exact (abs_le.mp (hf _)).2

theorem bounded (hf : ∀ z, |F z| ≤ C) (v : Grid k r) : |upper F C v| ≤ C :=
  abs_le.mpr ⟨le_csSup ⟨_,bound hf⟩ (mem_insert ..),csSup_le nonempty (bound hf)⟩

theorem majorize (hf : ∀ z, |F z| ≤ C) (hx : regular x) (hy : dist y x < width r) :
    F y ≤ upper F C (mark r x) :=
  le_csSup ⟨_,bound hf⟩ (Or.inr ⟨x,y,hx,rfl,hy,rfl⟩)

theorem upper_at (hf : ∀ z, |F z| ≤ C) (hx : regular x) (hc : ContinuousAt F x) :
    Tendsto (fun r => upper F C (mark r x)) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  filter_upwards [width_zero.eventually_lt_const (show 0 < δ/3 by positivity)] with r hr
  have hm := majorize hf hx (by simpa using width_pos r : dist x x < width r)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hm)]
  suffices h : upper F C (mark r x) ≤ F x + ε/2 by linarith
  apply csSup_le nonempty
  rintro a (ha|⟨w,y,hw,hw',hy,rfl⟩)
  · exact ha.le.trans (by linarith [(abs_le.mp (hf x)).1])
  have hu := diameter hw hx hw'
  have hv := hh (lt_of_le_of_lt (dist_triangle y w x) (by linarith))
  rw [Real.dist_eq,abs_lt] at hv
  linarith

theorem upper_law {μ : Measure Pair} [IsProbabilityMeasure μ] (hv : ∀ᵐ p ∂μ, Valid p)
    (hf : ∀ z, |F z| ≤ C) (hc : ∀ᵐ p ∂μ, ContinuousAt F (ideal k p)) :
    Tendsto (fun r => ∫ p, upper F C (readout (grid k r) p) ∂μ)
      atTop (𝓝 (∫ p, F (ideal k p) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun r => ((measurable_of_countable (upper (r := r) F C)).comp
      (label k r).meas).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => bounded hf _
  filter_upwards [hv,hc] with p hp h
  exact upper_at hf (regular_ideal hp _) h

end
end Tidal.Ranks
