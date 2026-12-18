import Tidal.Entropy.Cylinders

open Set Filter Topology Real
namespace Tidal.Entropy
noncomputable section
open BianchiIX MeasureTheory

/-! Finite-word entropy and mutual information for the two limiting
laws. The uniform error in block entropy is at most log 4. -/

open scoped ENNReal Classical

theorem log_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  exact ⟨by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem equivalent : phase ≤ (2:ℝ≥0∞) • gaussMeasure ∧ gaussMeasure ≤ (2:ℝ≥0∞) • phase := by
  have hp := log_two_pos
  have hu : ENNReal.ofReal (1/log 2) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr (by linarith [log_bounds.1]))
  have hl : 1 ≤ 2*ENNReal.ofReal (1/(2*log 2)) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
      ENNReal.one_le_ofReal,← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [log_bounds.2])
  constructor
  · intro s
    have h := mul_le_mul_right (gaussMeasure_bounds.1 s) (2:ℝ≥0∞)
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc] at h
    exact (le_mul_of_one_le_left' hl).trans h
  intro s
  refine (gaussMeasure_bounds.2 s).trans ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left hu _

theorem integrals (k : ℕ) : Integrable (fun x => sum x k) gaussMeasure ∧
    (∫ x, sum x k ∂gaussMeasure) = k*h := by
  induction k with
  | zero => simp [sum,birkhoffSum]
  | succ k ih =>
    have he := measurePreserving_gaussMap.iterate k
    have ht : (∫ x, cost (gaussMap^[k] x) ∂gaussMeasure) = h := by
      rw [← integral_map he.measurable.aemeasurable
        (by rw [he.map_eq]; exact integrable_cost.aestronglyMeasurable),he.map_eq,mean]
    have hi := he.integrable_comp_of_integrable integrable_cost
    simp only [Function.comp_def] at hi
    simp only [sum,birkhoffSum_succ] at ih ⊢
    exact ⟨ih.1.add hi,by rw [integral_add ih.1 hi,ih.2,ht,Nat.cast_succ]; ring⟩

variable {k : ℕ} {x : ℝ}

theorem cyl_sub (w : GaussWords k) : gaussCylinder w.val ⊆ Ioo (0:ℝ) 1 := by
  rintro _ ⟨y,hy,rfl⟩
  exact gaussWord_mem_open_unit _ w.property.2 hy

theorem mass_bounds (x : ℝ) (k : ℕ) :
    len x k ≤ 2*gaussMass k (word x k) ∧ gaussMass k (word x k) ≤ 2*len x k := by
  have hl := equivalent.1 (cyl x k)
  have hu := equivalent.2 (cyl x k)
  have he : phase (cyl x k) = ENNReal.ofReal (len x k) := by
    have hs : cyl x k ⊆ Ioo (0:ℝ) 1 := cyl_sub (word x k)
    rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr hs,length]
  rw [Measure.smul_apply,smul_eq_mul,he] at hl hu
  have ha := ENNReal.toReal_mono (by finiteness) hl
  have hb := ENNReal.toReal_mono (by finiteness) hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (len_pos _ _).le] at ha hb
  exact ⟨ha,hb⟩

theorem mass_pos (w : GaussWords k) : 0 < gaussMass k w := by
  obtain ⟨a,ha⟩ := exists_digitPrefix w.val w.property.2
  rw [w.property.1] at ha
  have he : word (gaussCode a) k = w := by
    apply Subtype.ext
    rw [word,digits_code]
    exact ha
  rw [← he]
  linarith only [(mass_bounds (gaussCode a) k).1,len_pos (gaussCode a) k]

def info (w : GaussWords k) := -log (gaussMass k w)

theorem Point.surprise (hx : Point x) (k : ℕ) :
    |info (word x k)-sum x k| ≤ 2*log 2 := by
  obtain ⟨h1,h2⟩ := mass_bounds x k
  have h3 := log_le_log (len_pos x k) h1
  have h4 := log_le_log (mass_pos _) h2
  rw [log_mul (by norm_num) (mass_pos _).ne'] at h3
  rw [log_mul (by norm_num) (len_pos _ _).ne'] at h4
  have he := abs_le.mp (hx.information k)
  rw [info,abs_le]
  constructor <;> linarith

def entropy (k : ℕ) := ∑' w : GaussWords k, gaussMass k w * info w

theorem shannon (k : ℕ) :
    HasSum (fun w => gaussMass k w * info w) (entropy k) ∧
    |entropy k-k*h| ≤ 2*log 2 := by
  obtain ⟨hi,he⟩ := integrals k
  let I (w : GaussWords k) := ∫ x in gaussCylinder w.val, sum x k ∂gaussMeasure
  let D (w : GaussWords k) := gaussMass k w*info w-I w
  have hs : HasSum I (k*h) := he ▸ hasSum_gaussCylinder_integral hi k
  have ht := (gaussMass_hasSum k).mul_right (2*log 2)
  rw [one_mul] at ht
  have hb (w : GaussWords k) : ‖D w‖ ≤ gaussMass k w*(2*log 2) := by
    let A := gaussCylinder w.val
    have hc (c : ℝ) : (∫ _ in A, c ∂gaussMeasure) = gaussMass k w*c := setIntegral_const c
    have hu : Integrable (fun x => info w - sum x k) (gaussMeasure.restrict A) :=
      (integrable_const _).sub hi.restrict
    have he' : D w = ∫ x in A, info w - sum x k ∂gaussMeasure := by
      rw [integral_sub (integrable_const _) hi.restrict,hc]
    rw [he',← hc]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hu.norm (integrable_const _) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_gaussCylinder _),
      ae_restrict_of_ae ae_gaussMeasure_irrational] with x hx hir
    have hp : Point x := ⟨cyl_sub w hx,hir⟩
    rw [Real.norm_eq_abs,← hp.eq_word hx]
    exact hp.surprise k
  have hd := (Summable.of_norm_bounded ht.summable hb).hasSum
  have hf : HasSum (fun w => gaussMass k w*info w) ((∑' w, D w)+k*h) := by
    simpa only [D,sub_add_cancel] using hd.add hs
  have hm := hd.norm_le_of_bounded ht hb
  unfold entropy
  rw [hf.tsum_eq,add_sub_cancel_right]
  exact ⟨hf,hm⟩

/-- Mutual information for a limiting pair law with Gauss marginals. -/
def shared (p : GaussWords k → GaussWords k → ℝ) :=
  ∑' u, ∑' v, p u v * log (p u v / (gaussMass k u*gaussMass k v))

def diagonal (k : ℕ) (u v : GaussWords k) := if v = u then gaussMass k u else 0
def independent (k : ℕ) (u v : GaussWords k) := gaussMass k u*gaussMass k v

theorem shared_diagonal (k : ℕ) : shared (diagonal k) = entropy k := by
  apply tsum_congr
  intro u
  rw [tsum_eq_single u (fun v hv => by simp [diagonal,hv])]
  simp [diagonal,info]

theorem shared_independent (k : ℕ) : shared (independent k) = 0 := by
  simp [shared,independent]

theorem information_rate {clock : ℕ → ℝ}
    (ht : Tendsto (fun n : ℕ => clock n/n) atTop (𝓝 h)) :
    Tendsto (fun k => shared (diagonal k)/clock k) atTop (𝓝 1) ∧
    Tendsto (fun k => shared (independent k)/clock k) atTop (𝓝 0) := by
  have hu : Tendsto (fun k : ℕ => k*h/k) atTop (𝓝 h) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    field_simp
  have hs := bounded_change (fun k => (shannon k).2) hu
  constructor
  · have hv := hs.div ht hpos.ne'
    rw [div_self hpos.ne'] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    rw [shared_diagonal,Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (k:ℝ) ≠ 0)]
  simp only [shared_independent,zero_div]
  exact tendsto_const_nhds

end
end Tidal.Entropy
