import Tidal.Reduced.Shield
import Tidal.Pilot.System
import Tidal.Impulse.Drift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon
open Pilot
variable {m : Charge} {α β : ℝ → Plane} {D D' : Pilot.System P} {w : ℝ} {p₀ : Plane}

theorem causal (hR : Remaining R V) (ht : A ≤ B) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc A B, ∃ v, HasDerivAt f v s ∧ |v| ≤ V s) :
    |f B-f A| ≤ R A-R B := by
  rw [← neg_sub_neg (R B) (R A)]
  refine Impulse.two_sided (h := -R) ht ?_
  intro s hs
  obtain ⟨v,hv,h⟩ := hf s hs
  exact ⟨_,_,hv,(hR.deriv s).neg,by simpa using h⟩

theorem flight {F : Pilot.Form} (hR : Remaining R V)
    (h : Pilot.Form.Valid P F)
    (hv : ∀ s ∈ Icc A B, ∀ y, F.speed (s,y) ≤ V s)
    (hf : ∀ s ∈ Icc A B, Flight F α s)
    (ht : s ∈ Icc A B) : |α s 0-α A 0| ≤ R A-R s := by
  apply causal (f := fun s => α s 0) hR ht.1
  intro u hu
  have he := Icc_subset_Icc_right ht.2 hu
  exact ⟨_,(hf u he).dposition,((Pilot.Form.travel (h.positive _) (h.causal _) _).le.trans
    (hv _ he _))⟩

theorem metric_eq (h : full g p = full G p) (m : Charge) :
    let u := metric g m
    let v := metric G m
    u.l p = v.l p ∧ u.m p = v.m p ∧ u.k p = v.k p ∧ u.speed p = v.speed p ∧ u.push p = v.push p := by
  obtain ⟨hv,hf,hq⟩ := (join_eq ..).mp h
  simp [metric,Pilot.weight,Pilot.root,World.twist,World.density,World.ell,AreaWave.a,AreaWave.l,
    AreaWave.b,factor,shifted,hv,hf,hq]

theorem drive_eq {q : Plane} (h : Solution P g) (H : Solution P' G) (hm : 0 < m.twist)
    (he : (g.record s).Germ (G.record s) (q 0)) :
    (metric g m).drive s q = (metric G m).drive s q := by
  have hd : ∀ᶠ z in 𝓝 (q 0), full g (s,z) = full G (s,z) := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz using agree h H hz
  have ha := hd.mono fun _ hz => metric_eq hz m
  have hu := valid h hm
  have hv := valid H hm
  have hg {F K : Weaver.Scalar} (hf : Smooth P F) (hk : Smooth P' K)
      (hh : ∀ᶠ z in 𝓝 (q 0), F (s,z) = K (s,z)) : ang F (s,q 0) = ang K (s,q 0) :=
    (ang_initial hf (f := Evolve.cut F s) rfl _).trans
      (((show Evolve.cut F s =ᶠ[𝓝 (q 0)] Evolve.cut K s from hh).deriv_eq).trans
        (ang_initial hk rfl _).symm)
  obtain ⟨hl,hM,hk,hc,hp⟩ := ha.self_of_nhds
  simp only [Pilot.Form.drive,Pilot.Form.angle,Pilot.Form.force,Pilot.Form.slope,
    Pilot.Form.ham,Pilot.Form.square,hl,hM,hk,hc,hp,hg hu.l hv.l (ha.mono fun _ h' => h'.1),
    hg hu.m hv.m (ha.mono fun _ h' => h'.2.1),hg hu.k hv.k (ha.mono fun _ h' => h'.2.2.1),
    hg hu.speed hv.speed (ha.mono fun _ h' => h'.2.2.2.1)]

end
end Tidal.Reduced
