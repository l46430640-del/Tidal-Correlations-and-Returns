import Tidal.Panorama.Boxes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

open Zoom (Dir)

def endpoint (a : Train) (i : ℕ) (s : Side) :=
  match s with
  | .incoming => incoming a i
  | .outgoing => outgoing a i

theorem edge (f : Band a i) (s : Side) :
    Site a i (endpoint a i s) ∧ |a.o.s (endpoint a i s)| = width a i ∧
    s.finalTilt a i*a.o.s (endpoint a i s) = |a.o.s (endpoint a i s)| := by
  cases s with
  | incoming =>
    have he := f.edges.1
    refine ⟨f.left.1,?_,?_⟩
    · rw [endpoint,f.left.2,abs_neg,abs_dir,abs_of_pos f.wide]
    rw [Side.finalTilt,Side.sign,endpoint,neg_one_mul,neg_mul,he,neg_neg,
      f.left.2,abs_neg,abs_dir,abs_of_pos f.wide]
  | outgoing =>
    have he := f.edges.2
    refine ⟨f.right.1,?_,?_⟩
    · rw [endpoint,f.right.2,abs_dir,abs_of_pos f.wide]
    rw [Side.finalTilt,Side.sign,endpoint,one_mul,he,f.right.2,abs_dir,abs_of_pos f.wide]

def tolerance (a : Train) (i : ℕ) (δ : ℝ) := 67*small a i+2*lip a i δ

theorem tends (a : Train) (δ : ℝ) : Tendsto (fun i => tolerance a i δ) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    ((small_limit a).const_mul 67).add ((scale_limit a δ).const_mul 2)

def Ends (a : Train) (i : ℕ) (c θ x M ε : ℝ) (p : List Dir) : Prop :=
  ∀ s : Side, ∃ g : Rotation, g.m.N = major x ∧ g.m.P*g.m.h/2 = s.sign*radius x ∧
    g.m.z = 0 ∧ Fits (chartAt a c (endpoint a i s) θ) g M ε p

theorem windows (a : Train) (hd : 0 < δ) (hM : 0 ≤ M) (p : List Dir) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in atTop, ∀ c θ x : ℝ, δ ≤ |sin θ| → Estimate a i x →
      Ends a i c θ x M (tolerance a i δ*D) p := by
  obtain ⟨D,hD,hd'⟩ := uniform a hM p
  have hh := (tends a δ).mul_const D
  rw [zero_mul] at hh
  refine ⟨D,hD,?_⟩
  filter_upwards [bands a,hd',hh.eventually (gt_mem_nhds one_pos)]
    with i hi hfit hv c θ x hs e s
  obtain ⟨f,ht,he⟩ := edge hi s
  have hu : s.finalTilt a i^2+(0:ℝ)^2 = 1 := by
    rcases s.side a i with h|h <;> norm_num [h]
  obtain ⟨g,hg,hb⟩ := start f e hu c θ
  have hl := edges ht (s.side a i) he hd hs
  refine ⟨g,by rw [hg]; rfl,?_,by rw [hg]; rfl,hfit _ f c θ _ hv g
    (hb.trans (add_le_add le_rfl hl))⟩
  rw [hg]
  simp only [profile,Side.finalTilt,radius]
  rcases (orientation a i).1 with he|he <;> rw [he] <;> ring

theorem maximum (a : Train) (hM : 0 ≤ M) (p : List Dir) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t θ, Peak a i t θ → ∀ c x, Estimate a i x →
      ∃ g : Rotation, Taub.Transition g.m (parameter x) (radius x) (major x) (1-major x) ∧
        Fits (chartAt a c t θ) g M (small a i*C) p := by
  obtain ⟨C,hC,hc⟩ := throughout a hM p
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with i hi t θ hp c x e
  obtain ⟨g,hg,h⟩ := hi t (Ioo_subset_Icc_self hp.location) c θ x e
  exact ⟨g,⟨shape e.large,.inl (by rw [hg]; rfl),by rw [hg]; exact hp.tilt_zero⟩,h⟩

end
end Tidal.Panorama
