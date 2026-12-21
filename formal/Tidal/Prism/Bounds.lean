import Tidal.Prism.Twin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

theorem throughout (a : Train) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (incoming a i) (outgoing a i),
      ∀ θ x : ℝ, Estimate a i x →
      let h := tilt (a.o.s t) θ
      let z := spin (a.o.s t) θ
      Twin (Scales a.o t θ) (Theta a.o t θ) (Weyl a.o t θ)
        (major x) (1/x) (dir a i*radius x*h) (oriented (dir a i) h z) (C*small a i) := by
  obtain ⟨ε,C,hε,hC,h⟩ := comparison
  have ht := (small_limit a).const_mul 67
  rw [mul_zero] at ht
  refine ⟨C*67,by linarith only [hC],?_⟩
  filter_upwards [bands a,ht.eventually (gt_mem_nhds hε)] with i hi hs t ht θ x e
  rw [mul_assoc]
  exact h (hi.between ht) e (angle_unit _ _) (by simp [Panorama.defect]) hs.le

theorem ideal (s : Side) (a : Train) (i : ℕ) :
    (s.finalTilt a i)^2+(0:ℝ)^2 = 1 ∧
    oriented (dir a i) (s.finalTilt a i) 0 = ↑(s.sign : ℝ) ∧
    ∀ x, dir a i*radius x*s.finalTilt a i = s.sign*radius x := by
  rcases (orientation a i).1 with h|h <;>
    cases s <;> simp [oriented,Side.finalTilt,Side.sign,h] <;>
    apply Complex.ext <;> norm_num

theorem windows (a : Train) (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ θ x : ℝ, δ ≤ |sin θ| → Estimate a i x →
      ∀ s : Side, let t := endpoint a i s
      Twin (Scales a.o t θ) (Theta a.o t θ) (Weyl a.o t θ)
        (major x) (1/x) (s.sign*radius x) ↑(s.sign : ℝ) (C*Panorama.tolerance a i δ) := by
  obtain ⟨ε,C,hε,hC,h⟩ := comparison
  refine ⟨C,hC,?_⟩
  filter_upwards [bands a,(tends a δ).eventually (gt_mem_nhds hε)] with i hi he θ x hs e s
  obtain ⟨f,ht,hu⟩ := edge hi s
  obtain ⟨hb,hz,hy⟩ := ideal s a i
  have hv := edges ht (s.side a i) hu hd hs
  have hr := h f e hb (add_le_add le_rfl hv) he.le
  rw [hz,hy] at hr
  exact hr

end
end Tidal.Prism
