import Tidal.Plateau.Forecast

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

/-- A true matrix supports all reports up to this absolute error. -/
def Model (W : Mat) (T Z z K : ℝ) :=
  ∀ N : Mat, weight (W-N) ≤ exp (2*T-K*log T) →
    Resolves N T Z (K*log T) ∧
      |Tilt.phase N-z| ≤ exp (K*log T-2*T)*(1+weight (W-N))

def Allows (K m l Y : ℝ) := m+l+K*log (max 2 Y) ≤ 2*Y

def loss (K : ℝ) := 2*(K+1+2*(K+|2*log (1-1/2)|))

theorem positive (hk : 0 < K) : 0 < loss K := by unfold loss; positivity

theorem models (p : Actual g b) (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) t, t ∈ Icc (b.lead i) (b.beat i) →
      Model (a • f.weyl g t) (b.area i) (log (b.a.o.φ (b.parameter t)))
        (gaussMap^[i] x) K :=
  p.instrument_error hm ha

theorem Model.exact (h : Model W T Z z K) : Resolves W T Z (K*log T) :=
  (h W (by simp only [sub_self,Optics.weight,Optics.power,Matrix.zero_apply,Complex.normSq_zero,
    Finset.sum_const_zero,sqrt_zero]; exact (exp_pos _).le)).1

theorem Model.phase (h : Model W T Z z K) (ht : 4 ≤ T) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : weight (W-N) ≤ exp l) (hc : m+l+(K+1)*log T ≤ 2*T) :
    Resolves N T Z (K*log T) ∧ |Tilt.phase N-z| ≤ exp (-m) := by
  have hd := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ T)
  have hh := h N (hn.trans (exp_le_exp.mpr (by
    linarith only [hc,hm,hd,log_pos (by norm_num : (1:ℝ) < 2)])))
  refine ⟨hh.1,hh.2.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (one_le_exp_iff.mpr hl) hn) (exp_pos _).le).trans ?_)⟩
  rw [← two_mul,show (2:ℝ)*exp l = exp (log 2+l) by
    rw [exp_add,exp_log two_pos],← exp_add,exp_le_exp]
  linarith only [hc,hd]

end
end Tidal.Readout
