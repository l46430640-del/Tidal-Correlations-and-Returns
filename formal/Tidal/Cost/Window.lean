import Tidal.Cost.Intermediate
import Tidal.Precision.Digits

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}

theorem resize (g : Series b p C δ l j t) (hu : ↑s.u ≤ l)
    (hx : ∀ᶠ i in s.u, s.height i ≤ Xi (b.T (j i)))
    (ht : ∃ v, Read s (fun i => b.T (j i)) v) :
    Visit s b j t C := by
  have h := (forward g.late).mono_left hu
  have hw := g.wide.filter_mono hu
  have hv := visit h hw
  have ep : Epoch s (fun _ => b) j C := ⟨.of_forall fun _ => g.controlled,
    (hx.and hv.epoch.height).mono fun _ hi => hi.1.trans hi.2,ht⟩
  refine ⟨ep,hw,?_⟩
  obtain ⟨x,m⟩ := ep.base
  obtain ⟨h,z,_,_,v,_⟩ := central_window ep m hw (fun i => p (t i) 0)
  have he := v.brief g.positive (g.buffer.filter_mono hu) (v.nonzero (g.event.filter_mono hu))
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [hv.starts,hx,he,s.top.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃ h₄
  change Start b.o (Xi (b.T (j i))) (t i) at h₁
  exact ⟨h₁.active,h₄,h₂.trans h₁.large,by linarith,by linarith [h₁.cool]⟩

end
end Tidal.Cost
