import Tidal.Deviation.Windows

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! One conull set for all bounded functions of k consecutive surviving
labels. The label space may be countably infinite. -/

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def readout (W : (ℕ → Pair) → ι) (p : Pair) := W (fun i => moves i i p)
def listed (W : (ℕ → Pair) → ι) (p : Pair) (f g : ℕ → ℕ) (i : ℕ) :=
  W (fun r => moves (f (i+r)) (g (i+r)) p)
def mass (W : (ℕ → Pair) → ι) (v : ι) := invariant.real {p | v = readout W p}

structure Label (W : (ℕ → Pair) → ι) (k : ℕ) : Prop where
  meas : Measurable (readout W)
  length : ∀ s t : ℕ → Pair, (∀ i < k, s i = t i) → W s = W t
  fixed : ∀ᵐ p ∂invariant, ∀ᶠ n in atTop, ∀ q, Valid q → Same n n p q → readout W p = readout W q

variable {W : (ℕ → Pair) → ι} {k : ℕ}

def atom (W : (ℕ → Pair) → ι) (v : ι) (s : ℕ → Pair) :=
  (if v = W s then (1:ℝ) else 0) - mass W v

theorem Label.meas_eq (h : Label W k) (v : ι) : MeasurableSet {p | v = readout W p} :=
  measurableSet_eq_fun measurable_const h.meas

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem Label.local_atom (h : Label W k) (v : ι) : Local (atom W v) k := by
  constructor
  · intro s
    have hv : mass W v ≤ 1 := measureReal_le_one
    have hl : 0 ≤ mass W v := measureReal_nonneg
    unfold atom
    split <;> rw [abs_le] <;> constructor <;> linarith
  intro s t he
  rw [atom,atom,h.length s t he]

theorem Label.test (h : Label W k) (v : ι) : Test (atPair (atom W v)) := by
  have he : atPair (atom W v) = fun p => {p | v = readout W p}.indicator
      (fun _ => (1:ℝ)) p - invariant.real {p | v = readout W p} := by
    funext p
    by_cases hh : v = readout W p <;> simp [atPair,atom,indicator,mass,← show W (fun i => moves i i p) =
      readout W p from rfl,hh]
  rw [he]
  apply centered (h.meas_eq v)
  filter_upwards [h.fixed] with p hp
  filter_upwards [hp] with n hn q hq hs
  simp only [hn _ hq hs]

theorem Label.law (h : Label W k) {F : ι → ℝ} {C : ℝ} (hf : ∀ v, |F v| ≤ C) :
    HasSum (fun v => mass W v*F v) (∫ p, F (readout W p) ∂invariant) := by
  have hi : Integrable (fun p => F (readout W p)) invariant :=
    (integrable_const C).mono' ((measurable_of_countable F).comp h.meas).aestronglyMeasurable
      (Eventually.of_forall fun p => hf _)
  have hd : Pairwise fun u v : ι =>
      Disjoint {p | u = readout W p} {p | v = readout W p} :=
    fun _ _ hn => disjoint_left.mpr fun _ h1 h2 => hn (Eq.trans h1 (Eq.symm h2))
  have he := hasSum_integral_iUnion (fun v => h.meas_eq v) hd hi.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (Eventually.of_forall fun p =>
    mem_iUnion.mpr ⟨readout W p,rfl⟩)] at he
  convert! he using 1
  funext v
  let U := {p | v = readout W p}
  calc
    _ = ∫ _ in U, F v ∂invariant := (setIntegral_const _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (h.meas_eq v)] with p hp
      exact congrArg F hp

theorem Label.prob (h : Label W k) : HasSum (mass W) 1 := by
  simpa using h.law (F := fun _ => (1:ℝ)) (C := 1) (by simp)

def survivors (W : (ℕ → Pair) → ι) (p : Pair) (s t : ℕ → Finset ℕ) (N : ℕ) :=
  listed W p (indices N (s N)) (indices N (t N))

def Frequencies (W : (ℕ → Pair) → ι) (p : Pair) :=
  ∀ s t, Matching s t → ∀ (F : ι → ℝ) (C : ℝ), (∀ v, |F v| ≤ C) →
    Tendsto (fun N => (∑ i ∈ Finset.range (s N).card, F (survivors W p s t N i))/(s N).card)
      atTop (𝓝 (∫ q, F (readout W q) ∂invariant))

theorem Label.frequencies (h : Label W k) : ∀ᵐ p ∂area, Frequencies W p := by
  filter_upwards [ae_all_iff.mpr fun v => (h.local_atom v).robust (h.test v)] with p hp s t hs F C hf
  let J := survivors W p s t
  let m := fun n => (s n).card-1
  have he (v : ι) : Tendsto (fun N => empiricalMass (J N) (m N) v) atTop (𝓝 (mass W v)) := by
    have hm := (hp v s t hs).add_const (mass W v)
    rw [zero_add] at hm
    refine hm.congr' ?_
    filter_upwards [hs.positive] with n hn
    rw [empiricalMass,show m n+1 = (s n).card from Nat.sub_add_cancel hn]
    have hq : listSum (atom W v) p (indices n (s n)) (indices n (t n)) (s n).card =
        (∑ i ∈ Finset.range (s n).card, if v = J n i then (1:ℝ) else 0)-(s n).card*mass W v := by
      simp only [listSum,onList,atom,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul,J,survivors,listed]
    rw [hq,inv_mul_eq_div]
    field_simp
    ring
  have hm := probability_weighted_tendsto (fun N => empiricalMass_nonneg (J N) (m N))
    (fun i => show 0 ≤ mass W i from measureReal_nonneg) (fun N => empiricalMass_hasSum (J N) (m N)) h.prob he hf
  rw [(h.law hf).tsum_eq] at hm
  refine hm.congr' ?_
  filter_upwards [hs.positive] with n hn
  rw [(empiricalMass_weighted_hasSum _ _ _).tsum_eq,
    show m n+1 = (s n).card from Nat.sub_add_cancel hn,inv_mul_eq_div]

def token (x : ℝ) := (digit x 0,bit x)
def record (n : ℕ) (s : ℕ → Pair) (i : Fin n) := (token (s i).1,token (s i).2)

theorem mbit : Measurable bit := by
  apply measurable_to_bool
  rw [show bit ⁻¹' {true} = Iio median by ext x; simp [bit]]
  exact measurableSet_Iio

theorem mtoken : Measurable token := (mdigit 0).prodMk mbit

theorem token_fixed (i : ℕ) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ n in atTop, ∀ y, Point y → Agree n x y →
      token (gaussMap^[i] x) = token (gaussMap^[i] y) := by
  filter_upwards [(measurePreserving_gaussMap.iterate i).quasiMeasurePreserving.ae
    (stable_lt (a := median)),ae_gaussMeasure_mem_unit,ae_gaussMeasure_irrational] with x hp hu hi
  obtain ⟨m,hm⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (i+m+1)] with n hn y hy h
  have hx : Point x := ⟨hu,hi⟩
  have he := h.shift (m := i) (n := m+1) (by omega)
  unfold token
  rw [← (hx.iter _).nat_digit,← (hy.iter _).nat_digit,he 0 (by omega)]
  simp only [bit,hm _ (Nat.le_succ _) _ (hy.iter _) he]

theorem record_label (n : ℕ) : Label (record n) n := by
  constructor
  · apply measurable_pi_lambda
    intro i
    exact (mtoken.comp (measurable_moves i i).fst).prodMk (mtoken.comp (measurable_moves i i).snd)
  · intro s t he
    funext i
    simp only [record,he i i.isLt]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr token_fixed),
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr token_fixed)] with p hp hq
  filter_upwards [eventually_all.mpr fun i : Fin n => hp i,
    eventually_all.mpr fun i : Fin n => hq i] with k hk hk' q hv hs
  funext i
  exact Prod.ext (hk i _ hv.1 hs.1) (hk' i _ hv.2 hs.2)

theorem matched_records : ∀ᵐ p ∂area, ∀ k, Frequencies (record k) p :=
  ae_all_iff.mpr fun k => (record_label k).frequencies

end
end Tidal.Deviation
