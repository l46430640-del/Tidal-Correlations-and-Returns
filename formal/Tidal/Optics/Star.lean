import Tidal.Optics.Principal

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Calibration of the unpaired side, including its
direction relative to the observer's boost. -/

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {f g u : ι → ℂ}

theorem ordered (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hz : z ≠ 0) (he : (point H P h z).re = Pencil.center a b b) :
    ∃ f g u, (∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i)) ∧
      CRead s f (leading H P h z a b) ∧
      CRead s g (side H P h z b) ∧ CRead s u (side H P h z a) := by
  obtain ⟨f,g,u,hd,hf,hg,hu⟩ := modes m e
  change CRead s f (leading H P h z a b) at hf
  refine ⟨f,g,u,?_,hf,hg,hu⟩
  filter_upwards [read_simple hf hg hu (distinct e m.unit_sq hz),
    read_lt hf hu (singled e m.unit_sq he),read_lt hg hu (third_gap e m.unit_sq)]
    with i hs h₁ h₂ using ⟨affine (hd i),hs,h₁,h₂⟩

def scaledSize (r : Polar) (ℓ : ℝ) (v : Velocity) (H : ℝ) (low : Bool := false) :=
  (result (Boost.rest r ℓ v) low).magnitude*ℓ^2/H^2

variable {c d : s.K} {low : Bool}

theorem magnitude (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hv : ∀ᶠ i in s.u, (v i).unit) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hs : ∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low)
    (hc' : c = a ∨ c = b) (hu : CRead s u (side H P h z c)) {H₀ : ι → ℝ} (hH : Read s H₀ H) :
    ∃ l > 0, Read s (fun i => scaledSize (r i) (ℓ i) (v i) (H₀ i) low) l ∧
      l^2 = k^2*(c*(1-2*(point H P h z).re)) := by
  have hc := e.circle (e.radius_eq m.unit_sq)
  have h₀ : cx H ≠ 0 := (map_ne_zero _).mpr e.pos.ne'
  have ht := ((m.angle.div (CRead.ofNat s 4) (by norm_num)).mul hu).div (hH.cast.pow 2)
    (pow_ne_zero _ h₀)
  rw [shape e] at ht
  obtain ⟨l,hl',hn,he⟩ := ht.norm
  have hv' : ns (point H P h z-cx c) = c*(1-2*(point H P h z).re) ∧ 0 < c := by
    rcases hc' with rfl|rfl
    · exact ⟨hc.z_a,hc.pos_a⟩
    exact ⟨hc.z_b,hc.pos⟩
  rw [map_mul,e.radius_eq m.unit_sq,hv'.1] at he
  have hpos := mul_pos (pow_pos e.radius 2) (mul_pos hv'.2 hc.unit)
  refine ⟨l,hn.lt_of_ne (fun he' => ?_),hl'.congr ?_,he⟩
  · rw [← he',sq,zero_mul] at he
    exact hpos.ne he
  filter_upwards [hl,instrument_eq m.valid hl hv hs] with i hi he
  change ‖Tides.phase (r i)/4*u i/(H₀ i:ℂ)^2‖ =
    (instrument r ℓ v i low).magnitude*ℓ i^2/H₀ i^2
  rw [he,← relative_eq _ hi]
  simp only [relative,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def dark (d : Data) := d.m < d.G

theorem positions (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b) (hz : z ≠ 0)
    (hc : c = a ∧ d = b ∨ c = b ∧ d = a) :
    Simple (leading H P h z a b) (side H P h z d) (side H P h z c) ∧
      (n = H*c ∨ n = H*d) ∧ c+d = 1 := by
  have hd := distinct e m.unit_sq hz
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hd,identify m e,e.sum⟩
  exact ⟨⟨hd.xz,hd.xy,hd.yz.symm⟩,(identify m e).symm,(add_comm ..).trans e.sum⟩

theorem branch (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hs : ∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low) (hz : z ≠ 0)
    (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (hf : CRead s f (leading H P h z a b))
    (hg : CRead s g (side H P h z d)) (hu : CRead s u (side H P h z c)) :
    Read s (fun i => amp (v i)^2*(instrument r ℓ v i low).G) 1 ∧
      ((n = H*c ∧ ∀ᶠ i in s.u, dark (instrument r ℓ v i low)) ∨
       (n = H*d ∧ ∀ᶠ i in s.u, ¬dark (instrument r ℓ v i low))) := by
  obtain ⟨hd,hn,hsum⟩ := positions m e hz hc
  rcases hn with hn|hn
  · obtain ⟨h₁,h₂,h₃⟩ := readings p (axes m e hn hsum) hf hg hu hd
    obtain ⟨hG,hm⟩ := read_gain m.valid hl p hs h₁ h₂ h₃ (add_zero 2)
    refine ⟨hG,.inl ⟨hn,?_⟩⟩
    filter_upwards [hm.lt hG zero_lt_one] with i hi
    exact lt_of_mul_lt_mul_left hi (sq_nonneg _)
  have hs' : Simple _ _ _ := ⟨hd.xz,hd.xy,hd.yz.symm⟩
  obtain ⟨h₁,h₃,h₂⟩ := readings p (axes m e hn ((add_comm ..).trans hsum)) hf hu hg hs'
  have hflip (x y z : ι → ℂ) {a : s.K} (hx : Read s
      (fun i => sizeOfMode (A (r i)) (v i) (x i) (z i) (y i)) a) :
      Read s (fun i => sizeOfMode (A (r i)) (v i) (x i) (y i) (z i)) a := by
    exact hx.congr (.of_forall fun i => by simp only [sizeOfMode,flip _ (x i) (y i) (z i)])
  obtain ⟨hG,hm⟩ := read_gain m.valid hl p hs (hflip _ _ _ h₁) (hflip _ _ _ h₂)
    (hflip _ _ _ h₃) (zero_add 2)
  refine ⟨hG,.inr ⟨hn,?_⟩⟩
  filter_upwards [hG.lt hm one_lt_two] with i hi
  exact (lt_of_mul_lt_mul_left hi (sq_nonneg _)).not_gt

end
end Tidal.Optics
