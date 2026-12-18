import Tidal.Plateau.Clipping

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Logbook
open BianchiIX

/-- A single logarithmic bound covers all times, frames and allowed
measurement errors, even if their choices depend on the era. -/
theorem uniform (b : Logbook A C x) {P : ℕ → Type} [∀ i, Nonempty (P i)]
    {R : ∀ i, P i → ℝ → Prop} (hm : ∀ i p, Monotone (R i p))
    (h : ∀ s : Scale ℕ, b.Zoom s → ∀ p : ∀ i, P i, ∀ᶠ i in s.u, R i (p i) (10*s.height i)) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ p, R i p (K*log (b.area i)) := by
  let bad (i n : ℕ) := ∃ p, ¬R i p (n*log (b.area i))
  let m i := Nat.findGreatest (bad i) i
  have hx (i) : ∃ p, m i ≠ 0 → ¬R i p (m i*log (b.area i)) := by
    by_cases he : m i = 0
    · exact ⟨Classical.arbitrary _,fun h => (h he).elim⟩
    obtain ⟨p,hp⟩ := show bad i (m i) from Nat.findGreatest_of_ne_zero rfl he
    exact ⟨p,fun _ => hp⟩
  choose p hp using hx
  have ht := b.area_top.eventually (eventually_gt_atTop 1)
  obtain ⟨D,hD,hd⟩ := Cost.logarithmic (f := fun i => m i*log (b.area i)/10)
    (forward b.era.late) (by
      intro s hu hh hr
      filter_upwards [h s ⟨hu,hh,hr⟩ p,ht.filter_mono hu,s.top.eventually (eventually_gt_atTop 0)]
        with i hi hi' hs
      rw [abs_of_nonneg (by have := log_pos hi'; positivity)]
      by_cases he : m i = 0
      · simpa [he] using hs
      exact lt_of_not_ge fun hn => hp i he (hm i _ (by linarith only [hn]) hi))
  obtain ⟨n,hn⟩ := exists_nat_gt (20*D)
  refine ⟨n,lt_trans (by positivity) hn,?_⟩
  filter_upwards [hd,ht,b.compare_area,eventually_ge_atTop n] with i hi hi' hh hni q
  by_contra he
  have hm' : n ≤ m i := Nat.le_findGreatest hni ⟨q,he⟩
  have hg : 20*D < m i := hn.trans_le (Nat.cast_le.mpr hm')
  unfold current at hi
  linarith only [(abs_le.mp hi).2,mul_le_mul_of_nonneg_left hh hD.le,
    mul_lt_mul_of_pos_right hg (log_pos hi')]

end Logbook

namespace Logbook.Zoom
variable {D : ℝ} (r : b.Zoom s)
include r

theorem area_close :
    ∀ᶠ i in s.u, |b.area i-b.a.T (b.j i)| ≤ s.height i :=
  r.close_time b.last_in

theorem area_read : ∃ a, Read s b.area a := by
  obtain ⟨x,hx⟩ := r.reads
  apply bounded ((Read.two s).mul hx)
  filter_upwards [r.large,r.area_close,s.top.eventually (eventually_gt_atTop 0)] with i hi he hh
  unfold budget at hi
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem overhead (hD : 0 < D) : ∀ᶠ i in s.u, D*log (b.area i) ≤ s.height i := by
  obtain ⟨_,hc⟩ := r.area_read
  filter_upwards [hc.finite D⁻¹ (by positivity),
    (b.area_top.mono_left r.sub).eventually (eventually_gt_atTop 0)] with i h hi
  rwa [← le_inv_mul_iff₀ hD,log_le_iff_le_exp hi,← abs_of_pos hi]

theorem charge {g : ℕ → ℝ} (hg : Sharp.Fast s (b.budget s) g) :
    ∀ᶠ i in s.u, |g i| ≤ exp (10*s.height i-2*b.area i) := by
  filter_upwards [hg.estimate,r.area_close,s.top.eventually (eventually_gt_atTop 0)]
    with i hi he hh
  apply hi.trans
  rw [exp_le_exp,budget]
  linarith only [hh,(abs_le.mp he).2]

theorem tolerate {F : ℕ → ℂ} (hD : 0 < D)
    (hF : ∀ᶠ i in s.u, ‖F i‖ ≤ exp (D*log (b.area i)-2*b.area i)) :
    Sharp.CFast s (b.budget s) F := by
  have hh : ∀ᶠ i in s.u, ‖F i‖ ≤ exp (-(b.budget s i+s.height i)) := by
    filter_upwards [r.overhead hD,hF,r.area_close,s.top.eventually (eventually_gt_atTop 0)]
      with i hi ht he hp
    apply ht.trans
    rw [exp_le_exp,budget]
    linarith only [hi,hp,(abs_le.mp he).1]
  exact Tilt.parts.mpr
    ⟨.of_bound (hh.mono fun _ h => (Complex.abs_re_le_norm _).trans h),
      .of_bound (hh.mono fun _ h => (Complex.abs_im_le_norm _).trans h)⟩

end Logbook.Zoom

namespace Logbook
open BianchiIX Tilt

def sharp (b : Logbook A C x) (i : ℕ) (D : ℝ) :=
  exp (D*log (b.area i)-2*b.area i)

structure Flash (b : Logbook A C x) (D : ℝ) (i : ℕ) where
  time : ℝ
  value : ℂ
  during : time ∈ b.band i
  near : ‖value-S (body b.a b.θ time)‖ ≤ b.sharp i D

theorem flashes (b : Logbook A C x) {D : ℝ} (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ p : b.Flash D i,
      p.value ≠ 0 ∧ S (body b.a b.θ p.time) ≠ 0 ∧
      |spread p.value-1-gaussMap^[i] x| ≤ b.sharp i K := by
  let _ : ∀ i, Nonempty (b.Flash D i) :=
    fun i => ⟨⟨_,_,b.last_in i,by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩⟩
  apply b.uniform (P := b.Flash D) (R := fun i p k =>
    p.value ≠ 0 ∧ S (body b.a b.θ p.time) ≠ 0 ∧
    |spread p.value-1-gaussMap^[i] x| ≤ exp (k-2*b.area i))
  · intro i p a d h hg
    exact ⟨hg.1,hg.2.1,hg.2.2.trans (exp_le_exp.mpr (sub_le_sub_right h _))⟩
  intro s r p
  obtain ⟨hn,he⟩ := from_signal r ⟨r.large,.of_forall fun _ => le_rfl⟩
    (f := fun i => (p i).time) (fun i => (p i).during)
    (σ := fun i => (p i).value) (r.tolerate hD (.of_forall fun i => (p i).near))
  filter_upwards [hn,r.charge he] with i hn' he'
  rw [b.chain.rank,← sub_sub] at he'
  exact ⟨hn'.1,hn'.2,he'⟩

end Logbook

end
end Tidal.Letter
