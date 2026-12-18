import Tidal.Science.Strip

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tidal.Zoom Tides Residue
open Zoom.Side

namespace Logbook
variable {A C x : ℝ} (b : Logbook A C x)

def identified (t : ℝ) := Spectral.recover (S (body b.a b.θ t)) ∈ Ioo (5/2:ℝ) 3
def picked (k : ℕ) := ∃ t ∈ b.events k, b.identified t

theorem agreement :
    ∀ᶠ i in atTop, b.identified (b.w.hit i) ↔ Shadow.q b.a.r i ∈ Ioo (5/2:ℝ) 3 := by
  obtain ⟨L,hL⟩ := distinguish C b.clear
  filter_upwards [(b.a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually
    (eventually_ge_atTop L),eventually_ge_atTop b.w.initial] with i hi ht
  have h := b.record.hit i ht
  exact (hL ⟨b.a,i,b.track.toControlled,_,b.θ _,h.1,((b.track.full i).speed _ h.1).1⟩ hi).2
    (Or.inl h.2)

theorem pick :
    ∀ᶠ k in atTop, b.picked k ↔ b.marked k := by
  obtain ⟨L,hL⟩ := b.agreement.exists_forall_of_atTop
  filter_upwards [b.chain.increasing.tendsto_atTop.eventually (eventually_ge_atTop L)]
    with k hk
  rw [picked,b.hits]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,hp⟩
    obtain ⟨hi,hj⟩ := Finset.mem_Ioc.mp hi
    exact ((b.selected (i := i) (k := k) ⟨hi,hj⟩).mp ((hL _ (hk.trans hi.le)).mp hp)).1
  intro h
  have ht := ((b.contains k).mp h).1
  have hi : b.j (k+1)-1 ∈ Ioc (b.j k) (b.j (k+1)) := ⟨by omega,by omega⟩
  refine ⟨_,⟨_,Finset.mem_Ioc.mpr hi,rfl⟩,(hL _ (hk.trans hi.1.le)).mpr ?_⟩
  exact (b.selected hi).mpr ⟨h,by omega⟩

def incomingTime (i : ℕ) := incoming.center b.a i
def outgoingTime (i : ℕ) := outgoing.center b.a i

theorem inside :
    ∀ᶠ i in atTop, |b.a.o.s (b.w.hit i)| < width b.a i := by
  apply ultra
  intro u hu
  have hp : Tendsto (prev (fun _ => b.a) id) u atTop :=
    (b.a.diverges.comp (tendsto_sub_atTop_nat 1)).mono_left hu
  let s := slow hp
  have e : Prior s (fun _ => b.a) id C :=
    ⟨.of_forall fun _ => b.track.toControlled,by
      simpa only [one_mul] using! hp.eventually (Selection.log_dominated 2 1),slow_time hp⟩
  obtain ⟨x,m⟩ := (now e).base
  have ha : ∀ᶠ i in u, b.d ≤ |sin (b.θ (b.w.hit i))| :=
    .of_forall fun i => ((b.track.full i).speed _ (b.record.hitArc i)).1
  obtain ⟨h,z,p⟩ := view e m (t := b.w.hit) (θ := fun i => b.θ (b.w.hit i))
    (.of_forall b.record.hitArc) b.clear ha
  have hz := p.nonzero (((eventually_ge_atTop b.w.initial).filter_mono hu).mono
    fun i hi => .inl (b.record.hit i hi).2)
  rcases u.em (fun i => |b.a.o.s (b.w.hit i)| < width b.a i) with he|he
  · exact he
  have hf := tiny (s := s) (f := fun i => |b.a.o.s (b.w.hit i)|)
    (by norm_num : (0:ℝ) < 1/2) (he.mono fun i hi => by
      change 1/2*log (b.a.T (i-1))^2 ≤ _
      rw [width] at hi
      linarith only [not_lt.mp hi])
  have handle (j : ℕ → ℕ) (hj : ∀ᶠ i in u, b.w.hit i ∈ leg b.a (j i)) : False := by
    obtain ⟨_,hd,_⟩ := read_dir s (fun _ => b.a) j
    exact hz (compressed hd hj b.clear ha hf p.re p.im).2
  exact ((Ultrafilter.eventually_or.mp (p.location.mono fun _ ht => legs ht)).elim
    (handle _) (handle _)).elim

theorem bracket {M : ℝ} (hb : 0 ≤ M) :
    ∀ᶠ i in atTop, b.identified (b.w.hit i) →
      TidalBand b.a i b.d M ∧ b.incomingTime i < b.w.hit i ∧ b.w.hit i < b.outgoingTime i ∧
        (S (body b.a b.θ (b.incomingTime i))).re ∈ Ioo (44/100:ℝ) (56/100) ∧
        (S (body b.a b.θ (b.outgoingTime i))).re ∈ Ioo (70/100:ℝ) (89/100) := by
  have hp : Tendsto (prev (fun _ => b.a) id) atTop atTop :=
    b.a.diverges.comp (tendsto_sub_atTop_nat 1)
  have hj : ∀ᶠ i in atTop, 0 < id (i : ℕ) := eventually_gt_atTop _
  have hw := Zoom.passages (.of_forall fun _ => b.track.toControlled) hj hp b.clear
    (θ := fun i => b.θ (b.w.hit i))
    (.of_forall fun i => ((b.track.full i).speed _ (b.record.hitArc i)).1)
  obtain ⟨B,hB⟩ := Zoom.bands C b.clear hb
  filter_upwards [hw,b.agreement,hp.eventually (eventually_ge_atTop B),hj,b.inside] with i hi ha h₁ h₂ hs hm
  have h := hB b.a b.track.toControlled i h₂ h₁ (Ioo_subset_Icc_self (ha.mp hm))
  have hl := (hi.edge incoming.cases_sign).1
  have hr := (hi.edge outgoing.cases_sign).1
  rw [← abs_coordinate b.a i] at hs
  have hh := b.record.hitArc i
  have fl : coordinate b.a i (b.incomingTime i) = -width b.a i :=
    (hi.edge incoming.cases_sign).2.trans (neg_one_mul _)
  have fr : coordinate b.a i (b.outgoingTime i) = width b.a i :=
    (hi.edge outgoing.cases_sign).2.trans (one_mul _)
  exact ⟨h,((Zoom.increasing b.a i).lt_iff_lt hl.arc hh).mp (fl.trans_lt (abs_lt.mp hs).1),
    ((Zoom.increasing b.a i).lt_iff_lt hh hr.arc).mp ((abs_lt.mp hs).2.trans_eq fr.symm),h.measured hb b.θ
    (((b.track.full i).speed _ hl.arc).1) (((b.track.full i).speed _ hr.arc).1)⟩

end Logbook

end
end Tidal.Letter
