import Tidal.Pulse.Carry

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Estimates simultaneous in the initial data, the number of the
sweep, position on the sweep and direction of travel. -/

structure Controlled (a : Train) (C : ℝ) : Prop where
  tail : Tail a.o C
  late : a.Late (4*C) (3/2)
  branch : ∀ i, 1 ≤ a.T i * |a.r i-1/2|
  margin : ∀ i, 1 ≤ a.T i * |a.r i-Flux.cutLevel|

theorem controlled {C σ l : ℝ} {u : Flux.Base} {a : Train} (hf : Selection.Family C σ u)
    (hl : l ∈ Selection.selected C σ u) (ha : Selection.Launch a (Selection.datum u l)) :
    Controlled a C := by
  obtain ⟨hp,hm,_⟩ := ha.sizes hl.1.1 hf.eligible.grow
  obtain ⟨_,hc⟩ := Timing.chain hf hl ha
  exact ⟨tail hf hl ha,hc.late,hp.separated,hm⟩

structure Epoch {ι : Type} (s : Scale ι) (a : ι → Train) (j : ι → ℕ) (C : ℝ) : Prop where
  control : ∀ᶠ i in s.u, Controlled (a i) C
  height : ∀ᶠ i in s.u, s.height i ≤ (a i).T (j i)
  time : ∃ v, Read s (fun i => (a i).T (j i)) v

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}

theorem tiny {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ i in s.u, c*s.height i ≤ f i) :
    Read s (fun i => exp (-f i)) 0 :=
  small_iff.mpr ⟨c,hc,hf.mono fun _ hi => (abs_of_pos (exp_pos _)).le.trans
    (exp_le_exp.mpr (neg_le_neg hi))⟩

namespace Epoch
variable (e : Epoch s a j C)
include e

theorem next : Epoch s a (fun i => j i+1) C := by
  obtain ⟨u,hu⟩ := e.time
  refine ⟨e.control,e.height.mono fun i hi =>
    hi.trans ((a i).time_mono.monotone (Nat.le_succ _)),bounded (hu.pow 3) ?_⟩
  filter_upwards [e.control] with i hi
  obtain ⟨ht,hc,hb,_⟩ := hi.late.sizes (j i)
  have h0 := (hi.late.sizes (j i+1)).1
  rw [abs_of_nonneg (show 0 ≤ (a i).T (j i+1) by linarith only [h0])]
  exact hi.late.time_upper _ ht hc ((a i).tall (by linarith) (hi.late.speed _) hb).1

theorem here {k : ι → ℕ} (hk : ∀ᶠ i in s.u, j i ≤ k i ∧ k i ≤ j i+1) :
    Epoch s a k C := by
  obtain ⟨_,hu⟩ := e.time
  obtain ⟨_,hv⟩ := e.next.time
  have hl := hk.mono fun i hi => (a i).time_mono.monotone hi.1
  obtain ⟨_,ht,_⟩ := hu.between hv hl (hk.mono fun i hi => (a i).time_mono.monotone hi.2)
  exact ⟨e.control,(e.height.and hl).mono fun i hi => hi.1.trans hi.2,_,ht⟩

theorem error : Read s (fun i => (a i).B (3/2) (j i)) 0 :=
  tiny (f := fun i => (3/2)*(a i).T (j i)) (by norm_num : (0:ℝ)<3/2)
    (e.height.mono fun i hi => mul_le_mul_of_nonneg_left hi (by norm_num))

theorem gap {f : ι → ℝ} {x : s.K} (hf : Read s f x)
    (he : ∀ᶠ i in s.u, 1 ≤ (a i).T (j i) * |f i|) : x ≠ 0 := by
  obtain ⟨v,hv⟩ := e.time
  have h := (Read.one s).le (hv.mul hf.abs) he
  intro hx
  exact one_pos.not_ge (by simpa only [hx,abs_zero,mul_zero] using h)

theorem positive {f : ι → ℝ} {x : s.K} (hf : Read s f x)
    (he : ∀ᶠ i in s.u, 1 ≤ f i * (a i).T (j i)^2) : 0 < x := by
  obtain ⟨v,hv⟩ := e.time
  exact pos_of_mul_pos_left (zero_lt_one.trans_le
    ((Read.one s).le (hf.mul (hv.pow 2)) he)) (sq_nonneg _)

end Epoch

abbrev Prior {ι : Type} (s : Scale ι) (a : ι → Train) (j : ι → ℕ) (C : ℝ) :=
  Epoch s a (fun i => j i-1) C

theorem now (e : Prior s a j C) : Epoch s a j C :=
  e.here (.of_forall fun _ => by omega)

theorem fast (e : Prior s a j C) : Read s (fun i => thin (a i) (j i)) 0 := by
  obtain ⟨_,hu⟩ := (now e).next.time
  have hb := tiny one_pos (f := fun i => (a i).T (j i-1)) (s := s)
    (e.height.mono fun _ hi => by rwa [one_mul])
  simpa only [mul_zero] using! (hu.abs.pow 3).mul hb

end
end Tidal.Pulse
