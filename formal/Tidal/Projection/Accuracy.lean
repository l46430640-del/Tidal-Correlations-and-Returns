import Tidal.Projection.Concord
import Tidal.Projection.Record
import Tidal.Projection.Era

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant Letter
open Liouville Particle.Sky Tidal.Data
variable {A C x c : ℝ} {b : Logbook A C x} {s : Scale ℕ} {f : ℕ → ℝ}

def Accurate (M N : Mat) (ε : ℝ) :=
  Between (magnitude M) ∧ Between (magnitude N) ∧ Between (estimate N) ∧ residual M N ≤ ε

theorem noisy (b : Logbook A C x) {D : ℝ} (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, ∀ N,
      sufficient (b.tide t) N (b.area i) (K*log (b.area i)) →
      Accurate (b.tide t) N (exp (-(D*log (b.area i)))) := by
  let P i := b.band i × Mat
  let _ : ∀ i, Nonempty (P i) := fun i => ⟨⟨⟨_,b.first_in i⟩,0⟩⟩
  let R (i : ℕ) (p : P i) (k : ℝ) :=
    sufficient (b.tide p.1) p.2 (b.area i) k →
      Accurate (b.tide p.1) p.2 (exp (-(D*log (b.area i))))
  have h : ∀ s, b.Zoom s → ∀ p : ∀ i, P i, ∀ᶠ i in s.u, R i (p i) (10*s.height i) := by
    intro s r p
    rcases s.u.em (fun i => sufficient (b.tide (p i).1) (p i).2 (b.area i) (10*s.height i)) with hn|hn
    · obtain ⟨L,hm,hp⟩ := concord r 0 (f := fun i => (p i).1) (N := fun i => (p i).2)
        (fun i => (p i).1.2) hn
      filter_upwards [hm.between,hp.between,r.accuracy hD (hm.read hp)] with i hi he hu
      exact fun _ => ⟨hi.1,he.1,he.2,(le_abs_self _).trans hu⟩
    exact hn.mono fun _ hi h' => (hi h').elim
  obtain ⟨K,hk,he⟩ := b.uniform (P := P) (R := R) (fun _ _ _ _ ht hh hv =>
    hh (hv.mono ht)) h
  exact ⟨K,hk,he.mono fun i hi t ht N => hi ⟨⟨t,ht⟩,N⟩⟩

open scoped Matrix.Norms.Frobenius

theorem identical (M : Mat) (T H : ℝ) : sufficient M M T H :=
  Or.inl (by rw [sub_self,Precision.frobenius,norm_zero]; exact (exp_pos _).le)

theorem exact_record (b : Logbook A C x) (κ : ℝ) :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ b.band i,
      Accurate (b.tide t) (b.tide t) (exp (-(a*Flux.Xi (b.area i+κ)))) := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.last_in i⟩⟩
  obtain ⟨a,ha,he⟩ := uniform (P := fun i => b.band i)
    (f := fun _ t => residual (b.tide t) (b.tide t)) (Instant.xi_top.comp (forward b.era.late)) (by
      intro u hu p
      obtain ⟨_,hm,hp⟩ := concord (b.magnify hu) 0 (f := fun i => (p i).1)
        (N := fun i => b.tide (p i)) (fun i => (p i).2) (.of_forall fun _ => identical ..)
      exact hm.read hp)
  obtain ⟨_,_,hn⟩ := noisy b one_pos
  refine ⟨a/64,by positivity,?_⟩
  filter_upwards [he,shift b κ,hn] with i hi hs h t ht
  obtain ⟨hp,hq,hr,_⟩ := h t ht _ (identical ..)
  refine ⟨hp,hq,hr,(le_abs_self _).trans ((hi ⟨t,ht⟩).trans ?_)⟩
  rw [exp_le_exp,Function.comp_apply,current]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

end
end Tidal.Projection
