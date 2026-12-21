import Tidal.MotionPeak.Models

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

open Tides
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ B : ℝ}
    {t θ v d : ι → ℝ} {r : ι → Polar} {x : Core s.K} {n H D P L h z b u w : s.K}

def middle (a : Train) (j : ℕ) (t : ℝ) := |a.o.s t| ≤ a.T (j-1)/4

def test (a : Train) (j : ℕ) (t θ v d : ℝ) (C : ℝ) :=
  let r := pose a.o t θ
  if middle a j t then
    signal r v = 0 → Window a j t C ∧ 0 < slope r v d
  else U a.o t θ < 1 ∧ (signal r v = 0 → slope r v d < 0)

theorem short {o : Orbit} {t θ : ℝ} (h : |spin (o.s t) θ| < |sin θ|) :
    U o t θ < 1 := by
  have he : |sin θ| * U o t θ^2 = |spin (o.s t) θ| := by
    rw [U,div_pow,root_sq,one_pow,spin,abs_div,abs_of_pos (cone_pos ..)]
    ring
  have hh := he.trans_lt h
  by_contra! hu
  exact hh.not_ge (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hu))

theorem classify (e : Prior s a j C) (m : Anchor s a j x)
    (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i)) (hδ : 0 < δ)
    (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|)
    (hv : Read s v u) (hd : Read s d w)
    (hl : ∀ᶠ i in s.u, s.height i ≤ log ((a i).T (j i))^2) :
    ∀ᶠ i in s.u, test (a i) (j i) (t i) (θ i) (v i) (d i) C := by
  obtain ⟨h,z,f⟩ := view e m ht hδ ha
  rcases s.u.em (fun i => middle (a i) (j i) (t i)) with hs|hs
  · obtain ⟨n,D,p⟩ := central e m ht hs f.re f.im
    have hh : ∀ᶠ i in s.u, signal (atPoint a t θ i) (v i) = 0 →
        Window (a i) (j i) (t i) C ∧ 0 < slope (atPoint a t θ i) (v i) (d i) := by
      refine Ultrafilter.eventually_imp.mpr fun hy => ?_
      have hh := (mul_eq_zero.mp ((central_signal p hv).eq (Read.zero s) hy)).resolve_left m.sweep.nz
      have hz : z ≠ 0 := by
        intro hc
        have := p.unit_sq
        simp [hh,hc] at this
      have hr := (central_slope p hv hd).positive (sq_pos_of_ne_zero (mul_ne_zero m.sweep.nz hz))
      filter_upwards [hr,e.control,ht,hs,hl,f.brief hδ ha hz one_pos,
        tiny_drift e.control e.top] with i hi hc hu hm hl hb he
      exact ⟨⟨hc,hu,hb.trans ((one_mul _).le.trans hl),hm,he⟩,hi⟩
    filter_upwards [hs,hh] with i hi hx
    rw [test,if_pos hi]
    exact hx
  have he := tiny (s := s) (f := fun i => |(a i).o.s (t i)|) (by norm_num : (0:ℝ)<1/4)
    ((e.height.and hs).mono fun _ hi => by
      unfold middle at hi
      linarith only [hi.1,not_le.mp hi.2])
  have hk : ∃ k, Epoch s a k C ∧ ∀ᶠ i in s.u, t i ∈ leg (a i) (k i) := by
    rcases Ultrafilter.eventually_or.mp (ht.mono fun _ hi => legs hi) with hl|hl
    · exact ⟨_,e,hl⟩
    exact ⟨_,now e,hl⟩
  obtain ⟨k,ek,hk⟩ := hk
  obtain ⟨y,hy,_⟩ := read_dir s a k
  obtain ⟨rfl,rfl⟩ := compressed hy hk hδ ha he f.re f.im
  obtain ⟨_,_,_,_,_,p⟩ := model_far ek hk hy f.re f.im
  have h1 := f.im.abs.lt (Read.const s δ) (by rw [abs_zero]; exact Read.nn hδ)
  have h2 := Ultrafilter.eventually_imp.mpr (negative e ht p hv hd)
  filter_upwards [hs,h1,h2,ha] with i hi hv hx ha
  rw [test,if_neg hi]
  exact ⟨short (hv.trans_le ha),hx⟩

end
end Tidal.MotionPeak
