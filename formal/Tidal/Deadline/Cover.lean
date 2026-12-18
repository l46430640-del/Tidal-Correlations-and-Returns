import Tidal.Deadline.Tails
import Tidal.Watch.Uniform
import Tidal.Streak.Direction

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Resolution (count_gt log_count)
open Budget (tilt charge)

def level (i : ℕ) := log (Resolution.count i)
def premium (p : ℝ) (i : ℕ) := level i + (p/2)*log (level i)
def rate (i : ℕ) := log (48*level i)
def loss (p : ℝ) (i : ℕ) :=
  risk (tilt (level i)) (charge (tilt (level i)) (rate i)) (premium p i)

theorem level_top : Tendsto level atTop atTop := by
  have h : Tendsto Resolution.count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  exact tendsto_log_atTop.comp h

variable {p : ℝ}

private theorem estimate {i : ℕ} (hi : 4 ≤ level i) :
    gaussMeasure (gaussMap^[i] ⁻¹' toMeasurable phase (loss p i)) ≤
      ENNReal.ofReal (3072*Resolution.gauge p i) := by
  rw [(measurePreserving_gaussMap.iterate _).measure_preimage
    (measurableSet_toMeasurable ..).nullMeasurableSet]
  refine (equivalent.2 _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,measure_toMeasurable,← ENNReal.ofReal_ofNat (n := 2)]
  refine (mul_le_mul_right (tail hi (premium p i)) _).trans_eq ?_
  have hl : 0 < level i := by linarith
  have he : exp (premium p i) = Resolution.count i * level i ^ (p/2) := by
    rw [premium,exp_add,rpow_def_of_pos hl,mul_comm (p/2),level,
      exp_log (zero_lt_one.trans (count_gt i))]
  rw [← ENNReal.ofReal_mul two_pos.le,exp_neg,he,Resolution.gauge,level]
  congr 1
  ring

def Margin (p : ℝ) (S : Set ℝ) :=
  ∀ᶠ i in atTop, ∀ x ∈ S, gaussMap^[i] x ∉ loss p i

theorem cover (hp : 2 < p) :
    ∃ U : ℕ → Set ℝ, (∀ j, MeasurableSet (U j)) ∧
      (∀ j, Margin p (U j)) ∧ ∀ᵐ x ∂phase, ∃ j, x ∈ U j := by
  let E := fun i => gaussMap^[i] ⁻¹' toMeasurable phase (loss p i)
  have hm (i) : MeasurableSet (E i) := (measurable_gaussMap.iterate i) (measurableSet_toMeasurable ..)
  let U := fun n => ⋂ i ≥ n, (E i)ᶜ
  refine ⟨U,fun _ => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hm i).compl,
    fun n => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop n] with i hi x hx he
    exact mem_iInter₂.mp hx i hi (subset_toMeasurable _ _ he)
  have hs := ((Resolution.gauge_sum (zero_lt_two.trans hp)).mpr hp).mul_left 3072
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [bc (E := E) hs ((level_top.eventually (eventually_ge_atTop 4)).mono
    fun _ hi => estimate hi)] with x hx
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  exact ⟨n,mem_iInter₂.mpr hn⟩

def Piece (p x : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) :=
  ∃ S, x ∈ S ∧ (∀ ε ∈ D, Y ε ∈ S) ∧ Margin p S

variable {u : Flux.Base} {C σ : ℝ} {S : Set ℝ}

theorem pieces (hp : 2 < p) (h : Selection.Family C σ u) (hs : S ⊆ Selection.selected C σ u)
    (hm : MeasurableSet S) :
    ∀ᵐ l ∂volume.restrict S, ∀ D, MeasurableSet D → RightFull D →
      ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧
        Piece p (Selection.record u l) (fun ε => Selection.record u (l+ε)) U := by
  obtain ⟨V,hv,hp,ha⟩ := cover hp
  let E := fun i => S ∩ Selection.record u ⁻¹' V i
  have he (i) : MeasurableSet (E i) := hm.inter (Selection.measurable_record u (hv i))
  have ht (i) := (ae_restrict_iff' (he i)).mp
    (right_fibres (P := fun _ _ => True) (he i) (by simp))
  filter_upwards [ae_restrict_mem hm,(Watch.restrict h.fiber hs hm).pull ha,
    ae_restrict_of_ae (ae_all_iff.mpr ht)] with l hl hu hh D hD hd
  obtain ⟨i,hi⟩ := hu
  obtain ⟨_,U,hU,_,hr,h⟩ := hh i ⟨hl,hi⟩
  exact ⟨D ∩ U,inter_subset_left,hD.inter hU,Streak.full_inter hd hr,V i,hi,
    fun _ he => (h _ he.2).1.2,hp i⟩

end
end Tidal.Deadline
