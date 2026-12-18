import Tidal.Window.Compare
import Tidal.Rest.Reading

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Span

variable {s : Scale ℕ} {b : Train} {C δ : ℝ} {j : ℕ → ℕ} {t : ℕ → ℝ}
  {θ : ℝ → ℝ} {v : ℝ → Velocity} {X : Core s.K} {h z n : s.K}

theorem lifetime (p : View s (fun _ => b) j X t (θ ∘ t) h z)
    (m : Sample s (fun i => Frame.pose b.o (t i) (θ (t i))) n X.H 0 X.P h z)
    (l : Local s b.o t X.H) (hd : Rest.Depth s θ t δ) (hw : Data.Tail b.o C)
    (hv : Geodesic b.o θ v) (hz : z ≠ 0) (he : X.q < 2)
    (hy : X.first ≤ X.y h) (hy' : X.y h ≤ X.last) :
    ∃ F, Read s (fun i =>
      Duration.left b.o θ v (t i)/Particle.rate b.o θ v (t i)*b.o.h (t i)) F ∧
      Bounds (4*X.k*F) := by
  by_cases hm : Instant.moving b.o 0 (θ 0) (v 0)
  · have w := represent hw hv hm
    have hF := time_left w l m.rn m.rP m.rh hd.1 hd.2
    have hn := (Optics.positions m p.sweep hz (Or.inl ⟨rfl,rfl⟩)).2.1
    refine ⟨_,hF.congr ?_,moving p.toValid he hy hy' hn⟩
    filter_upwards [l.starts] with i hi
    change Duration.left b.o θ (replica b.o 0 θ v) (t i)*
      normal (b.o.h (t i)) (Frame.lapse b.o (t i) (θ (t i))) (replica b.o 0 θ v (t i)) = _
    have hh : replica b.o 0 θ v (t i) = v (t i) :=
      (hv.representation 0 (hv.zero.ge.trans hi.active)).symm
    simp only [hh,normal,Particle.rate,Duration.left,Duration.stop,exact_replica hv 0,div_eq_mul_inv,
      mul_inv_rev,inv_inv]
    ring
  have w := Rest.exceptional hw hv hm
  obtain ⟨ε,r⟩ := Rest.fit_at (p := Particle.reduce b.o θ v) p m
    (p.sweep.centers.1.trans_le hy) (hy'.trans_lt (p.sweep.end_era he)) p.read_k
    ((p.read_y p.re).div p.read_k p.sweep.radius.ne')
  obtain ⟨F,_,ha,hF,_⟩ := r.total_time w l hd (u := edge s (fun _ => b.o) t)
    (.of_forall fun _ => le_rfl)
  have h₁ := (Read.one s).le ha (r.range.mono fun _ h => (Rest.quadrature h).2.1)
  have h₂ := ha.le (Read.two s) (r.range.mono fun _ h => (Rest.quadrature h).2.2.1)
  have hh := hF.mul (w.slow l hd l.initial).G
  rw [mul_one] at hh
  refine ⟨_,hh.congr ?_,slow p.sweep.toShape he h₁ h₂⟩
  filter_upwards with i
  change Duration.left b.o θ v (t i)*(b.o.h (t i)/Frame.lapse b.o (t i) (θ (t i)))*
    (v (t i)).G = _
  simp only [Particle.rate,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem running (p : View s (fun _ => b) j X t (θ ∘ t) h z)
    (m : Sample s (fun i => Frame.pose b.o (t i) (θ (t i))) n X.H 0 X.P h z)
    (l : Local s b.o t X.H) (hd : Rest.Depth s θ t δ) (hw : Data.Tail b.o C)
    (hv : Geodesic b.o θ v) (hz : z ≠ 0) (he : X.q < 2)
    (hy : X.first ≤ X.y h) (hy' : X.y h ≤ X.last)
    {w : ℕ → ℝ} (hs : ∀ᶠ i in s.u, |w i| ≤ 1 ∧ HasDerivAt θ (b.o.R (t i)*w i) (t i)) :
    ∀ᶠ i in s.u, Running (Duration.left b.o θ v) (Pulse.gauge b (j i) θ)
      (origin b (j i)).k (t i) := by
  obtain ⟨F,hF,hl,hr⟩ := lifetime p m l hd hw hv hz he hy hy'
  have hy₀ := p.sweep.centers.1.trans_le hy
  have hy₁ := hy'.trans_lt (p.sweep.end_era he)
  have ha := p.read_y p.re
  have hb := p.read_k
  have hY : Read s (fun i => rateY (origin b (j i)) (body b θ (t i)) (w i))
      (X.rising (X.P*z*z)) :=
    (p.P.mul ((m.speed (hs.mono fun _ h => h.1)).mul p.im)).div
      ((Read.two s).mul p.H) (mul_pos two_pos p.pos).ne'
  have hR := ((hY.div (hb.add ha) (add_pos p.sweep.radius hy₀).ne').add
    (hY.div (hb.sub ha) (sub_pos.mpr hy₁).ne')).mul (hF.div l.sound p.pos.ne')
  rw [show X.rising (X.P*z*z)/(X.k+X.y h)+X.rising (X.P*z*z)/(X.k-X.y h) = _ from
    angular p.toValid p.unit hy₀ hy₁,mul_assoc,mul_div_cancel₀ _ p.pos.ne'] at hR
  filter_upwards [ha.positive hy₀,ha.lt hb hy₁,p.location,l.starts,hs,
    (Read.ofNat s 20).lt ((Read.ofNat s 13).mul hR) hl,
    ((Read.ofNat s 10).mul hR).lt (Read.ofNat s 49) hr] with i hi hj ht ht' hs' h1 h2
  have h₀ := hv.zero.ge.trans ht'.active
  have hD := (hv.dproper h₀).const_sub (Duration.stop b.o θ v)
  refine ⟨((Rest.falling hv).limit h₀).1,hi,hj,_,(Rest.falling hv).pos h₀,_,hD,
    Pulse.dy ht hs'.2,?_⟩
  rw [mul_div_cancel_right₀ _ (b.o.hpos ht'.active).ne'] at h1 h2
  exact ⟨h1,h2⟩

end Span

end
end Tidal.Letter
