import Tidal.Summits.Precision
import Tidal.Rest.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

open Duration
variable {o : Orbit} {F : ℝ → ℝ}

def remaining (F : ℝ → ℝ) (t : ℝ) := limUnder atTop F - F t

theorem reserves (h : Tail o C) (ht : o.a ≤ t) (θ : ℝ) :
    lower o t ≤ 2/3*Surge.reserve o θ t ∧ Surge.reserve o θ t ≤ o.R t := by
  have hv := o.hpos ht
  have hb := third h ht
  have hn := o.n_lt ht
  have hr := o.rpos ht
  have hp := lapse_pos ht θ
  rw [Surge.reserve,← mul_div_assoc,le_div_iff₀ hv,div_le_iff₀ hv]
  constructor
  · have hu := (base_le h ht θ).trans (hn.le.trans hb)
    have hh : lower o t ≤ lapse o t θ := by
      linarith only [lower_le h ht θ,mul_le_mul_of_nonneg_left hu hp.le]
    linarith only [mul_le_mul hh hb hv.le hp.le,hp]
  rw [mul_comm (o.R t)]
  exact (lapse_le h ht θ).trans (mul_le_mul_of_nonneg_right hn.le hr.le)

theorem normal_bounds (h : Tail o C) (hF : ∀ t ≥ o.a, HasDerivAt F (lapse o t θ) t)
    (ht : o.a ≤ t) :
    lower o t ≤ remaining F t ∧ remaining F t ≤ 8/3*o.R t := by
  obtain ⟨_,hl,hb⟩ := Surge.lifetime le_rfl hF
  rw [remaining,hl.limUnder_eq]
  obtain ⟨hd,hu⟩ := reserves h ht θ
  exact ⟨hd.trans (hb t ht).1,(hb t ht).2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

theorem logarithmic (h : Tail o C) (ht : o.a ≤ t)
    (hl : lower o t ≤ u) (hu : u ≤ 8/3*o.R t) :
    Duration.Range (Duration.B C 0) (o.T t) (-log u) := by
  have hv := lower_pos ht
  have hp := hv.trans_le hl
  have hx := (h.large t ht).1
  have he := log_ge_one h ht
  refine ⟨?_,?_⟩
  · have hh := log_le_log hp hu
    rw [log_mul (by norm_num) (o.rpos ht).ne'] at hh
    have hh' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    have h2 := log_le_sub_one_of_pos two_pos
    rw [show (8:ℝ)/3 = 4/3*2 by norm_num,log_mul (by norm_num) two_ne_zero] at hh
    change 2 ≤ -log (o.R t) at hx
    rw [Orbit.T]
    linarith only [hh,hh',h2,hx]
  have hw : |log (o.φ t)| ≤ 8*C*o.T t*log (o.T t)^3 := (h.rough _ ht).twist
  have h1 : 0 < o.T t := zero_lt_two.trans_le hx
  have hh := mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0 ≤ o.T t*log (o.T t)^3 from mul_nonneg h1.le (pow_nonneg (zero_le_one.trans he) _))
  unfold Duration.B
  linarith only [hh,hw,neg_le_abs (log (o.φ t)),log_lower ht,log_le_log hv hl,
    le_mul_of_one_le_right h1.le (one_le_pow₀ he (n := 3))]

theorem normal_gauge (h : Tail a.o C)
    (hF : ∀ t ≥ a.o.a, HasDerivAt F (lapse a.o t θ) t) :
    Polarity.Gauge a (fun t => -log (remaining F t)) (Duration.B C 0) := by
  have hs : StrictMonoOn F (Ici a.o.a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun _ ht => (hF _ ht).continuousAt.continuousWithinAt
    intro t ht
    rw [(hF _ (interior_subset ht)).deriv]
    exact lapse_pos (interior_subset ht) _
  refine ⟨by unfold Duration.B; positivity,fun t ht u hu htu => ?_,fun t ht =>
    logarithmic h ht (normal_bounds h hF ht).1 (normal_bounds h hF ht).2⟩
  exact neg_lt_neg (log_lt_log ((lower_pos hu).trans_le (normal_bounds h hF hu).1)
    (sub_lt_sub_left (hs ht hu htu) _))

end
end Tidal.Summits
