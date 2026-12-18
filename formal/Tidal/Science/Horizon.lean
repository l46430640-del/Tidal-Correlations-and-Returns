import Tidal.Science.Ranks

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The integer predictor uses only the unperturbed record.
The first disagreement is indexed from zero, so its index is
also the number of matching bits before it. -/

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

namespace Logbook
variable (b : Logbook A C x)

def continuants : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => (b.length n * (continuants n).1 + (continuants n).2, (continuants n).1)

def alarm (ε : ℝ) := sInf {n | 1 ≤ ε*(b.continuants n).1^2}

theorem Q_eq (hx : Point x) (n : ℕ) :
    b.continuants n = gaussDenoms (Entropy.digits x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continuants,ih,gaussDenoms,b.digits,hx.nat_digit]

theorem predict_eq (hx : Point x) : b.alarm = Crossover.alarm x := by
  funext ε
  simp only [alarm,b.Q_eq hx,Crossover.alarm,Q]

end Logbook

namespace Law
variable (p : Law x Y D) (b : Logbook A C x) (c : ∀ ε, Logbook A C (Y ε))
include p

theorem fixed (n : ℕ) :
    ∀ᶠ ε in 𝓝[D] 0, ∀ i < n, b.word i = (c ε).word i ∧ b.length i = (c ε).length i := by
  filter_upwards [self_mem_nhdsWithin,p.common,((depth_top x).mono_left (nhdsWithin_mono 0 p.positive)).eventually
    (eventually_ge_atTop n)] with ε hε he hn i hi
  rw [b.word_eq,(c ε).word_eq,b.digits,(c ε).digits]
  have hh := (p.perturbed ε hε).continuous.valid
  rw [← hh.1.nat_digit,← hh.2.nat_digit,he.1 i (by omega)]
  exact ⟨he.2 _ (by omega),rfl⟩

theorem matrix : ∀ ε ∈ D, ∀ a d i j,
    Tendsto (frequency b (c ε) i j a d) atTop (𝓝 (1/4)) :=
  fun ε hε => (p.perturbed ε hε).product b (c ε)

theorem orders :
    Tendsto (fun ε => limUnder atTop (unequal b (c ε))) (𝓝[D] 0) (𝓝 (1/2)) ∧
    Tendsto (fun n => limUnder (𝓝[D] 0) (fun ε => unequal b (c ε) n)) atTop (𝓝 0) := by
  simp only [unequal_eq]
  exact p.toTrack.orders (fun _ he => (p.perturbed _ he).joint)

theorem uniform :
    TendstoUniformlyOn (fun ε N => unequal b (c ε) N-ramp (horizon ε) N)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  simp only [unequal_eq]
  exact p.toTrack.uniform

theorem lifetime :
    Tendsto (fun ε => first b (c ε)/horizon ε) (𝓝[D] 0) (𝓝 1) := by
  simp only [Letter.first_eq]
  exact p.toTrack.lifetime

theorem decimal :
    Tendsto (fun ε => first b (c ε)/(log (1/ε)/log 10)) (𝓝[D] 0) (𝓝 (log 10/h)) := by
  have he := (p.lifetime b c).mul_const (log 10/h)
  rw [one_mul] at he
  apply he.congr
  intro ε
  rw [horizon,m,one_div,log_inv]
  have := hpos
  field_simp

theorem earliest : ∀ᶠ ε in 𝓝[D] 0, First (fun i => b.word i ≠ (c ε).word i)
    (first b (c ε)) ∧ First (fun i => 1 ≤ ε*(b.continuants i).1^2) (b.alarm ε) := by
  obtain ⟨_,_,he⟩ := p.locate
  have hx := p.base.typical.1
  filter_upwards [he,p.base.scale.filter_mono (nhdsWithin_mono 0 p.positive)] with ε hh hs
  simp only [Letter.first_eq,b.word_eq,(c ε).word_eq,b.predict_eq hx,b.Q_eq hx]
  exact ⟨hh.2,hs.predict.2⟩

theorem prediction :
    (fun ε => (first b (c ε):ℝ)-b.alarm ε) =O[𝓝[D] 0] fun ε => log (m ε) := by
  simp only [Letter.first_eq,b.predict_eq p.base.typical.1]
  exact p.toTrack.prediction

end Law

end
end Tidal.Letter
