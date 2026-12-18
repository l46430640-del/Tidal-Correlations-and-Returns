import Tidal.Instant.Interval

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! Conservation to exponential accuracy on the forward layer.
All intermediate times in the mean value theorem can be used
as sample points. -/

structure Layer {ι : Type} (s : Scale ι) (o : ι → Orbit) (t : ι → ℝ) (H : s.K) : Prop where
  starts : ∀ᶠ i in s.u, Start (o i) (s.height i) (t i)
  sound : Read s (fun i => (o i).h (t i)) H
  pos : 0 < H

def edge {ι : Type} (s : Scale ι) (o : ι → Orbit) (t : ι → ℝ) (i : ι) :=
  endAt (o i) (s.height i) (t i)

def Inside {ι : Type} (s : Scale ι) (o : ι → Orbit) (t u : ι → ℝ) :=
  ∀ᶠ i in s.u, u i ∈ Icc (t i) (edge s o t i)

variable {ι : Type} {s : Scale ι} {o : ι → Orbit} {t u : ι → ℝ} {H P n : s.K}

namespace Layer
variable (p : Layer s o t H)
include p

theorem initial : Inside s o t t := p.starts.mono fun _ h => left_mem_Icc.mpr h.next.le
theorem terminal : Inside s o t (edge s o t) :=
  p.starts.mono fun _ h => right_mem_Icc.mpr h.next.le

theorem active (h : Inside s o t u) : ∀ᶠ i in s.u, (o i).a ≤ u i :=
  (p.starts.and h).mono fun _ hh => hh.1.active.trans hh.2.1

theorem width (h : Inside s o t u) : ∃ d, Read s (fun i => u i-t i) d := by
  obtain ⟨_,hr,_⟩ := Read.top s
  refine bounded (hr.div ((Read.ofNat s 32).mul p.sound) (mul_pos (by norm_num) p.pos).ne') ?_
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  exact sub_le_iff_le_add'.mpr hi.2

theorem wall (h : Inside s o t u) :
    Read s (fun i => (o i).R (u i)) 0 ∧ Read s (fun i => (o i).j (u i)) 0 ∧
    Read s (fun i => upperWall (o i) (u i)) 0 ∧ Read s (fun i => (o i).φ (u i)) 0 := by
  have hr : Read s (fun i => exp (-(s.height i/2))) 0 :=
    tiny (by norm_num : (0:ℝ)<1/2) (.of_forall fun _ => by linarith)
  refine ⟨squeezed hr ?_,squeezed hr ?_,squeezed hr ?_,squeezed hr ?_⟩
  all_goals
    filter_upwards [p.starts,h,p.active h] with i hi hh ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi.walls hh
  · rwa [abs_of_pos ((o i).rpos ha)]
  · exact h₂
  · rwa [abs_of_pos (show 0 < upperWall (o i) (u i) from mul_pos ((o i).rpos ha) (cosh_pos _))]
  rwa [abs_of_pos ((o i).φpos ha)]

theorem change {f g : ι → ℝ → ℝ} (h : Inside s o t u)
    (hd : ∀ᶠ i in s.u, ∀ w ∈ Icc (t i) (u i), HasDerivAt (f i) (g i w) w)
    (hs : ∀ w, Inside s o t w → Read s (fun i => g i (w i)) 0) :
    Read s (fun i => f i (u i) - f i (t i)) 0 := by
  have hh : ∀ᶠ i in s.u, ∃ w ∈ Icc (t i) (u i), f i (u i)-f i (t i) = (u i-t i)*g i w := by
    filter_upwards [h,hd] with i hi he
    have hx := mean (t := t i) (u := u i) (fun w hw => he w (by rwa [uIcc_of_le hi.1] at hw))
    rwa [uIcc_of_le hi.1] at hx
  let w := {i | ∃ y ∈ Icc (t i) (u i), f i (u i)-f i (t i) = (u i-t i)*g i y}
  have hw : w ∈ s.u := hh
  choose a ha hb using (fun i (hi : i ∈ w) => (show ∃ y ∈ Icc (t i) (u i),
    f i (u i)-f i (t i) = (u i-t i)*g i y from hi))
  let y (i) := if hi : i ∈ w then a i hi else t i
  have hy : ∀ᶠ i in s.u, y i ∈ Icc (t i) (u i) ∧
      f i (u i)-f i (t i) = (u i-t i)*g i (y i) := by
    filter_upwards [show ∀ᶠ i in s.u, i ∈ w from hw] with i hi
    simp only [y,dif_pos hi]
    exact ⟨ha _ hi,hb _ hi⟩
  have hi := hs y ((hy.and h).mono fun _ he =>
    ⟨he.1.1.1,he.1.1.2.trans he.2.2⟩)
  obtain ⟨_,hl⟩ := p.width h
  have hu := hl.mul hi
  rw [mul_zero] at hu
  exact hu.congr (hy.mono fun _ h' => h'.2.symm)

theorem energy (h : Inside s o t u) :
    Read s (fun i => (o i).h (u i)) H := by
  have he := p.change (f := fun i => (o i).h) (g := fun i w => -(o i).j w^2/2)
    h (p.starts.mono fun i hi _ hw => (o i).dh (hi.active.trans hw.1))
    (fun w hw => by simpa using ((p.wall hw).2.1.pow 2).neg.half)
  simpa using he.add p.sound

theorem speed (h : Inside s o t u) (hp : Read s (fun i => (o i).p (t i)) P) :
    Read s (fun i => (o i).p (u i)) P := by
  have he := p.change (f := fun i => (o i).p)
    (g := fun i w => -(o i).j w*upperWall (o i) w) h (by
      filter_upwards [p.starts] with i hi w hw
      convert! ((o i).flow w (hi.active.trans hw.1)).hp using 1
      unfold Orbit.j upperWall; ring) (by
        intro w hw
        obtain ⟨_,ha,hb,_⟩ := p.wall hw
        simpa using ha.neg.mul hb)
  simpa using he.add hp

theorem density (h : Inside s o t u) (hn : Read s (fun i => (o i).n (t i)) n) :
    Read s (fun i => (o i).n (u i)) n := by
  have he := p.change (f := fun i => (o i).n) (g := fun i w => -(o i).φ w/2)
    h (p.starts.mono fun i hi _ hw => ((o i).flow _ (hi.active.trans hw.1)).hn)
    (fun w hw => by simpa using (p.wall hw).2.2.2.neg.half)
  simpa using he.add hn

end Layer

end
end Tidal.Instant
