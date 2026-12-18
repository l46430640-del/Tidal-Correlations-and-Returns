import Tidal.Sheets.Ray
import Tidal.Boost.Regular
import Tidal.Gauge.Signal

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! Identification by tensor contractions in the same vacuum metric
as the signal. The axes need not be transported. -/

open Causal (Window)
variable {g : Weaver.Metric} {o : Orbit} {δ β c C x t A : ℝ} {b : Bool}

theorem local_match (m : Window g o C β δ c) (hx : 3*δ < β*sin x) :
    Vacuum.Local g o c t x := by
  have ho : IsOpen {p : Weaver.Point | 3*δ < β*sin p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  filter_upwards [ho.mem_nhds (show (t,x) ∈ _ from hx)] with p hp ht
  rw [Vacuum.Match,Vacuum.site,← o.area_eq ht]
  apply m.match_on p.1 ht p.2
  change 3*δ < β*sin p.2 at hp
  unfold Data.strip
  have hu : 0 < budget o p.1 := reach_pos _
  linarith only [hu,hp,m.small]

def readout (g : Weaver.Metric) (e : Axis → Boost.Four) (A x : ℝ) :=
  Gauge.measured g (Weaver.radius (A,x)) e

variable {a : Train} {j : ℕ} {e : Axis → Boost.Four}

theorem measure (m : Window g a.o C β δ c) (h : Verified a j δ)
    (ht : A ∈ Icc (enters a j) (leaves a j)) (hx : 3*δ < β*sin x) (he : Gauge.Ortho e) :
    Matrix.trace ((readout g e A x)^2) ≠ 0 ∧
    special (readout g e A x) = Gauge.parity e (sight a.o A x) := by
  let t := Causal.parameter a.o A
  have hu : a.o.a ≤ t := Causal.parameter_mem _ _
  have hp : Weaver.radius (A,x) = Vacuum.site a.o t x :=
    Prod.ext ((congrArg (fun u => exp (-u)) (Causal.parameter_eq
      ((launched a j).trans ht.1))).symm.trans (a.o.area_eq hu)) rfl
  have hv : (Particle.Velocity.mk 1 0 0 0).unit := by norm_num [Particle.Velocity.unit]
  have ha := pose_valid hu x
  have hb := lapse_pos hu x
  have hh : δ ≤ |sin x| := by
    have hl : 0 < δ := (reach_pos _).trans m.small
    have hz := le_abs_self (β*sin x)
    rw [abs_mul,m.sign,one_mul] at hz
    linarith only [hx,hz,hl]
  rw [readout,Gauge.denominator _ _ he hv,(Gauge.observer _ _ he hv).1,hp,
    (local_match m hx).reading_eq m.regular hu hv,Boost.index hv ha hb,Boost.regular hv ha hb]
  exact ⟨(h.point _ x 0 (located ht) hh (by simp)).1,rfl⟩

theorem identify (m : Window g a.o C β δ c) (h : Verified a j δ)
    (ht : A ∈ Icc (enters a j) (leaves a j)) (hx : 3*δ < β*sin x) (he : Gauge.Ortho e) :
    cut b (special (readout g e A x)) ↔ cut b (sight a.o A x) := by
  rw [(measure m h ht hx he).2,cut,cut,Gauge.crossing he,(Gauge.coordinates he _).1]

variable {T θ : ℝ → ℝ} {s : ℝ}
  (m : Window g a.o C β δ c) (r : Trip a j g β δ T θ s t)
include m r

theorem Trip.measured (h : Verified a j δ) (p : present a j b)
    (E : ℝ × ℝ → Axis → Boost.Four) (ho : ∀ q, Gauge.Ortho (E q)) :
    ∃! q : ℝ × ℝ, q ∈ (fun i => (T i,θ i)) '' Icc s t ∧
      cut b (special (readout g (E q) q.1 q.2)) := by
  have hi (u) (hu : u ∈ Icc s t) :=
    identify (b := b) m h ((r.walk m).within hu) (r.clear m hu) (ho (T u,θ u))
  obtain ⟨_,⟨⟨i,hu,rfl⟩,he⟩,hh⟩ := r.encounter m h p
  refine ⟨_,⟨mem_image_of_mem _ hu,(hi _ hu).mpr he⟩,?_⟩
  rintro q ⟨⟨k,hk,rfl⟩,hv⟩
  exact hh _ ⟨mem_image_of_mem _ hk,(hi _ hk).mp hv⟩

theorem Trip.no_era (h : Verified a j δ) (hr : a.r j ≤ 1/2)
    (he : Gauge.Ortho e) (u : ℝ) (hu : u ∈ Icc s t) :
    ¬cut true (special (readout g e (T u) (θ u))) := by
  have ht := (r.walk m).within hu
  rw [identify m h ht (r.clear m hu) he]
  intro k
  have ha : Sweep a j δ := ⟨h,⟨C,m.controlled⟩,m.small⟩
  obtain ⟨_,_,_,_,hh,_⟩ := (still h (ha.margin ((r.walk m).safe _ hu))).at_end (located ht) k
  exact hr.not_gt hh

theorem Trip.sequence (h : Verified a j δ) (hj : j ≠ 0) {u v : ℝ} {f : Axis → Boost.Four}
    (he : Gauge.Ortho e) (hf : Gauge.Ortho f) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t)
    (cu : cut false (special (readout g e (T u) (θ u))))
    (cv : cut true (special (readout g f (T v) (θ v)))) : T u < T v := by
  have w := r.walk m
  rw [identify m h (w.within hu) (r.clear m hu) he] at cu
  rw [identify m h (w.within hv) (r.clear m hv) hf] at cv
  have ha : Sweep a j δ := ⟨h,⟨C,m.controlled⟩,m.small⟩
  have hx := ha.margin (w.safe _ hv)
  have hp : present a j false := ⟨hj,by simp⟩
  have hm := (still h hx).earlier (occurrence h hp hx) ⟨located (w.within hv),cv⟩
  have hl : graph a j false (θ v) < light a.o (T v) := by
    have hh := strict_epoch _ (active (occurrence h hp hx).1) (Causal.parameter_mem _ _) hm
    unfold epoch at hh
    rwa [Causal.parameter_eq ((launched a j).trans (w.within hv).1)] at hh
  rw [ha.read hp (w.within hu) (w.safe _ hu)] at cu
  by_contra! hn
  have hd : |θ u-θ v| ≤ light a.o (T u)-light a.o (T v) := by
    rcases le_total v u with h'|h'
    · exact w.speed _ hv _ hu h'
    rw [abs_sub_comm]
    linarith only [w.speed _ hu _ hv h',(strict_light a.o).monotone hn]
  have hp' := (ha.lipschitz hp).dist_le_mul _ (w.safe _ hu) _ (w.safe _ hv)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hp'
  linarith only [hd,hp',cu,hl,le_abs_self (graph a j false (θ u)-graph a j false (θ v))]

end
end Tidal.Sheets
