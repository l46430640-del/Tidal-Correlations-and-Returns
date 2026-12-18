import Tidal.Sharp.Freeze

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-! The two entries linear in the wall couple different blocks. They
therefore contribute only in pairs to the two characteristic coefficients. -/

def axis (H P t : ℂ) := 2*H*P-2*P^2*t
def block (H P t : ℂ) := P^4*(1+t^2)-2*H*P^3*t

def X (r : Polar) := axis r.H r.P (Tides.phase r)
def B (r : Polar) := block r.H r.P (Tides.phase r)

def band (r : Polar) := pencil (data r)

theorem constraint {r : Polar} (hr : r.valid) :
    4*(r.n:ℂ)*(r.H-r.n) = r.P^2+r.J^2+r.D^2 := by
  exact_mod_cast hr.2.1

theorem minor_identity {r : Polar} (hr : r.valid) :
    minor (band r) - B r =
      ((r.J:ℂ)*r.J)*r.P^2 +
        ((r.C:ℂ)*r.J*2-(r.J:ℂ)*r.J*2*Tides.phase r)*(band r).bb +
        (r.J:ℂ)*r.J*Tides.phase r*(r.P^2*Tides.phase r-2*(r.H-(r.n:ℂ))*r.P) := by
  simp only [B,block,minor,band,pencil,data]
  linear_combination (r.P:ℂ)^2*constraint hr

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {b : ι → ℝ}
variable {n H D P h z : s.K}

structure Rates (s : Scale ι) (r : ι → Polar) (b : ι → ℝ) : Prop where
  j : Fast s (b/2) (fun i => (r i).J)
  c : Fast s (b/2) (fun i => (r i).C)

theorem off_axis (m : Sample s r n H D P h z) (d : Rates s r b) :
    CFast s (b/2) (fun i => (band (r i)).xy) ∧
    CFast s (b/2) (fun i => (band (r i)).xb) := by
  have f := d.c.cast.mul m.rP.cast
  have g := d.j.cast.mul (m.rH.sub m.rn).cast
  have k := (d.j.cast.mul m.rP.cast).mul m.angle
  constructor
  · apply (((f.add g).mul (CRead.ofNat s 2)).sub (k.mul (CRead.ofNat s 3))).congr
    exact .of_forall fun i => by simp only [band,pencil,data,Complex.ofReal_sub]; ring
  · exact (d.j.cast.mul m.rD.cast).congr (.of_forall fun i => mul_comm _ _)

theorem diagonal (m : Sample s r n H D P h z) :
    (∃ a, CRead s (fun i => (band (r i)).yy) a) ∧
    (∃ a, CRead s (fun i => (band (r i)).bb) a) ∧
    (∃ a, CRead s (fun i => (band (r i)).yb) a) := by
  have h₂ := CRead.ofNat s 2
  have h₃ := CRead.ofNat s 3
  have he := (m.rJ.cast.pow 2).add (m.rP.cast.pow 2)
  exact ⟨⟨_,(((h₂.mul m.rC.cast).mul m.rJ.cast).sub
    ((h₂.mul (m.rH.cast.sub m.rn.cast)).mul m.rP.cast)).add
    ((he.sub (h₃.mul (m.rJ.cast.pow 2))).mul m.angle)⟩,
    ⟨_,(he.mul m.angle).sub ((h₂.mul m.rP.cast).mul m.rn.cast)⟩,
    ⟨_,m.rD.cast.neg.mul m.rP.cast⟩⟩

theorem principal (m : Sample s r n H D P h z) (d : Rates s r b) :
    ∃ a, Close s b (fun i => (band (r i)).xx) (fun i => X (r i)) a := by
  have c := Close.refl (CRead.ofNat s 2) b
  have p := Close.refl m.rP.cast b
  have f := Close.refl m.angle b
  have hj := Close.vanish (by simpa only [map_zero,mul_zero] using
    (m.rJ.cast.mul m.rJ.cast)) (d.j.cast.pair d.j.cast)
  have hc := Close.vanish (by simpa only [map_zero,mul_zero] using
    (m.rC.cast.mul m.rJ.cast)) (d.c.cast.pair d.j.cast)
  have he := (((c.mul (Close.refl m.rH.cast b)).mul p).sub ((c.mul (p.pow 2)).mul f)).add
    ((hj.mul f).sub (hc.mul c))
  exact ⟨_,he.congr (.of_forall fun i => by simp only [band,pencil,data]; ring)
    (.of_forall fun i => by simp [X,axis])⟩

theorem minor_error (m : Sample s r n H D P h z) (d : Rates s r b) :
    CFast s b (fun i => minor (band (r i))-B (r i)) := by
  obtain ⟨_,hb⟩ := (diagonal m).2.1
  have f := d.j.cast.pair d.j.cast
  have g := d.c.cast.pair d.j.cast
  have h₂ := CRead.ofNat s 2
  have a := (f.mul (m.rP.cast.pow 2)).add
    (((g.mul h₂).sub ((f.mul h₂).mul m.angle)).mul hb)
  have k := ((m.rP.cast.pow 2).mul m.angle).sub
    ((h₂.mul (m.rH.cast.sub m.rn.cast)).mul m.rP.cast)
  exact (a.add ((f.mul m.angle).mul k)).congr (m.valid.mono fun _ hi => (minor_identity hi).symm)

def mainI (r : Polar) := X r^2-B r
def mainJ (r : Polar) := X r*B r

theorem parity (m : Sample s r n H D P h z) (d : Rates s r b) :
    CFast s b (fun i => quad (data (r i))-mainI (r i)) ∧
    CFast s b (fun i => cubic (data (r i))-mainJ (r i)) := by
  obtain ⟨hx,hy⟩ := off_axis m d
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩,⟨_,hw⟩⟩ := diagonal m
  obtain ⟨_,hc⟩ := principal m d
  have hd := minor_error m d
  have hm := (hu.mul hv).sub (hw.pow 2)
  constructor
  · apply ((((hc.pow 2).bound.sub hd).add (hx.pair hx)).add (hy.pair hy)).congr
    exact .of_forall fun i => by simp only [quad,I,mainI,band]; ring
  · have h₁ := (hc.bound.mul hm).add (hd.mul hc.right)
    have h₂ := ((hx.pair hy).mul hw).mul (CRead.ofNat s 2)
    apply (((h₁.add h₂).sub ((hx.pair hx).mul hv)).sub ((hy.pair hy).mul hu)).congr
    exact .of_forall fun i => by simp only [cubic,J,mainJ,band,minor]; ring

end
end Tidal.Sharp
