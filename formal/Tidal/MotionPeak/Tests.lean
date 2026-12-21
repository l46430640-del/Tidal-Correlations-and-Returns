import Tidal.MotionPeak.Levels

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β η A : ℝ}
open Tides Sharp

def Decisions (a : Train) (i : ℕ) (t θ : ℝ) :=
  let A := scalar a.o t θ
  let q := Shadow.q a.r i
  0 < A ∧ (A < 3/10 ↔ q < 2) ∧ (A < 1/(9*√2) ↔ q^2 < 2) ∧
  (A < 3/10 ↔ 1/2 < a.r i) ∧ (A < 1/(9*√2) ↔ Flux.cutLevel < a.r i)

theorem decisions (C : ℝ) :
    ∃ A : ℝ, ∀ a : Train, Controlled a C → ∀ i, A ≤ a.T (i-1) →
      ∀ t θ v, Summit a i C t θ v → Decisions a i t θ := by
  obtain ⟨L,hL⟩ := accuracy C 0 (show (1:ℝ)/2<1 by norm_num)
  have hh : ∀ᶠ w in scans C 0, ∀ v, Summit w.a w.j C w.t w.θ v → Decisions w.a w.j w.t w.θ := by
    apply ultra
    intro u hu
    have ht := (forward (start_top C 0)).mono_left hu
    let s := onScale ht
    obtain ⟨_,hr,_⟩ := Read.top s
    have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,.of_forall fun _ => le_rfl,_,hr⟩
    obtain ⟨x,p⟩ := e.base
    refine all_real fun v => Ultrafilter.eventually_imp.mpr fun hp => ?_
    have he := (((start_top C 0).mono_left hu).eventually (eventually_ge_atTop L)).and hp
    have ha := he.mono fun w hw => hL w hw.1 (v w) hw.2
    have hx := p.shadow e
    have hd : Read s (fun w => decode w.a.o w.t w.θ) x.q :=
      hx.adjust (tiny (s := s) (show (0:ℝ)<1/2 by norm_num)
        (f := fun w : Scan C 0 => 1/2*w.a.T w.j) (.of_forall fun _ => le_rfl)) (ha.mono fun _ h => h.2.2.1)
    filter_upwards [ha,Pulse.compare hd (Read.two _) p.threshold,
      Pulse.compare hx (Read.two _) p.threshold,
      Pulse.compare (hd.pow 2) (Read.two _) p.level,
      Pulse.compare (hx.pow 2) (Read.two _) p.level,p.live,p.high] with w h a b c d e f
    obtain ⟨hl,hr⟩ := thresholds h.1
    exact ⟨h.1,hl.trans (a.trans b.symm),hr.trans (c.trans d.symm),
      hl.trans (a.trans e.symm),hr.trans (c.trans f.symm)⟩
  obtain ⟨A,hA⟩ := scan_late hh
  exact ⟨A,fun a ha i hi t θ v hv => hA ⟨a,i,ha,t,θ,hv.arc,abs_nonneg _⟩ hi v hv⟩

/-- The two integers in a rational level need not grow at the same rate. -/
theorem rational (C : ℝ) (hη : η < 1) :
    ∃ A : ℝ, ∀ a : Train, Controlled a C → ∀ i, A ≤ a.T (i-1) →
      ∀ t θ v, Summit a i C t θ v → ∀ m n : ℕ, 0 < m → 0 < n →
        (m:ℝ)*n ≤ exp (η*a.T i) → SameSide (decode a.o t θ) (Shadow.q a.r i) (m/n) := by
  obtain ⟨L,hL⟩ := accuracy C 0 (by linarith : (1+η)/2 < 1)
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((joint_separation C).and
    (Selection.log_dominated 1 (8/(1-η))))
  refine ⟨max L H,fun a ha i hi t θ v hs m n hm hn hmn => ?_⟩
  obtain ⟨hl,hh⟩ := max_le_iff.mp hi
  have hq := (hL ⟨a,i,ha,t,θ,hs.arc,abs_nonneg _⟩ hl v hs).2.2.1
  obtain ⟨hj,hk⟩ := hH _ (hh.trans (a.time_mono.monotone (Nat.sub_le i 1)))
  apply Sharp.sides (hq.trans_lt (hj a i m n _ ha rfl hm hn ?_ ?_))
  · linarith only [mul_lt_mul_of_pos_right hη (zero_lt_two.trans_le (ha.late.sizes i).1),
      (ha.late.sizes i).1]
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hη)] at hk
  exact hmn.trans (exp_le_exp.mpr (by linarith only [hk]))

end
end Tidal.MotionPeak
