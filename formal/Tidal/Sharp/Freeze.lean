import Tidal.Sharp.Close
import Tidal.Sharp.Endpoint

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ}
variable {t : ι → ℝ} {C : ℝ} {b : ι → ℝ} {x : Core s.K}

/-- Both wall factors are bounded along the segment by the largest
displacement and the earlier of its two area times. -/
def rate (s : Scale ι) (a : ι → Train) (j : ι → ℕ) (t : ι → ℝ) (i : ι) :=
  2*(min ((a i).T (j i)) ((a i).o.T (t i)) - |(a i).o.s (t i)| - s.height i)

theorem reciprocal (e : Epoch s a j C) (m : Anchor s a j x) (t : ι → ℝ) :
    Fast s (rate s a j t) (fun i => (origin (a i) (j i)).q - Shadow.q (a i).r (j i)) := by
  have hp : Fast s (rate s a j t) (fun i => Shadow.phase (a i).r (j i)-(a i).r (j i)) := by
    apply Fast.of_bound
    obtain ⟨_,hr⟩ := e.time
    filter_upwards [e.control,e.top.eventually (endpoint (4*C)),hr.finite (1/9) (by norm_num),
      e.top.eventually (eventually_gt_atTop 0)] with i hi ha hs ht
    apply (ha _ _ hi.late.toGood rfl).trans
    change 0 < (a i).T (j i) at ht
    rw [abs_of_pos ht,← log_le_log_iff ht (exp_pos _),log_exp] at hs
    apply exp_le_exp.mpr
    unfold rate current
    linarith only [hs,min_le_left ((a i).T (j i)) ((a i).o.T (t i)),abs_nonneg ((a i).o.s (t i))]
  apply ((hp.mul m.read_q).mul (m.shadow e)).congr
  filter_upwards [e.control] with i hi
  have hr := ((a i).observed (j i)).1
  have hx := (hi.late.regular.exactPhase (j i)).1
  simp only [origin,Core.q,Shadow.q]
  field_simp

theorem walls {u : ι → ℝ} (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    (hs : ∀ᶠ i in s.u, u i ∈ uIcc ((a i).z (j i)) (t i)) :
    Fast s (rate s a j t/2) (fun i => (a i).o.j (u i)) ∧
    Fast s (rate s a j t/2) (fun i => upperWall (a i).o (u i)) := by
  have hu : ∀ᶠ i in s.u, |(a i).o.j (u i)| ≤ upperWall (a i).o (u i) ∧
      upperWall (a i).o (u i) ≤ exp (-((rate s a j t/2) i+s.height i)) := by
    filter_upwards [hw,hs] with i hi hl
    obtain ⟨ht,hd⟩ := inner hi.arc hl
    obtain ⟨hx,hy⟩ := wall _ (active ht)
    refine ⟨hx,hy.trans (exp_le_exp.mpr ?_)⟩
    have hk : min ((a i).T (j i)) ((a i).o.T (t i)) ≤ (a i).o.T (u i) := by
      rcases mem_uIcc.mp hl with h|h
      · exact min_le_of_left_le ((a i).o.T_strict.monotoneOn ((a i).starts _) (active ht) h.1)
      exact min_le_of_right_le ((a i).o.T_strict.monotoneOn (active hi.arc) (active ht) h.1)
    change _ ≤ -(rate s a j t i/2+s.height i)
    unfold rate
    linarith only [hk,hd]
  exact ⟨Fast.of_bound (hu.mono fun _ hi => hi.1.trans hi.2),
    Fast.of_bound (hu.mono fun _ hi => (abs_of_nonneg ((abs_nonneg _).trans hi.1)).le.trans hi.2)⟩

theorem change (e : Epoch s a j C) (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    {f g : ι → ℝ → ℝ}
    (hd : ∀ i u, Window (a i) (j i) u C → HasDerivAt (f i) (g i u) u)
    (hg : ∀ u : ι → ℝ, (∀ᶠ i in s.u, u i ∈ uIcc ((a i).z (j i)) (t i)) →
      Fast s b (fun i => g i (u i))) :
    Fast s b (fun i => f i (t i)-f i ((a i).z (j i))) := by
  simpa only [Fast,mul_sub] using window_change e hw
    (f := fun i v => exp (b i)*f i v)
    (g := fun i v => exp (b i)*g i v)
    (fun i u hu => (hd i u hu).const_mul _) (fun u hu _ => hg u hu)

theorem frozen (e : Epoch s a j C) (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C) :
    Fast s (rate s a j t) (fun i => (a i).o.h (t i)-(a i).H (j i)) ∧
    Fast s (rate s a j t) (fun i => (a i).o.p (t i)-(a i).o.p ((a i).z (j i))) := by
  constructor
  · apply change e hw (f := fun i => (a i).o.h)
      (g := fun i v => -(a i).o.j v^2/2) (fun i _ hi => (a i).o.dh (active hi.arc))
    intro u hu
    have hJ := (walls hw hu).1
    apply ((hJ.pair hJ).neg.mul (Read.const s (1/2))).congr
    exact .of_forall fun _ => by ring
  · apply change e hw (f := fun i => (a i).o.p)
      (g := fun i v => -(a i).o.j v*upperWall (a i).o v)
    · intro i v hi
      convert! ((a i).o.flow v (active hi.arc)).hp using 1
      unfold Orbit.j upperWall
      ring
    intro u hu
    obtain ⟨hJ,hC⟩ := walls hw hu
    exact hJ.neg.pair hC

end
end Tidal.Sharp
