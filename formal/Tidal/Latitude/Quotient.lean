import Tidal.Latitude.Accuracy
import Tidal.Sharp.Resolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

open Sharp

variable {ι : Type} {s : Scale ι} {B : ι → ℝ}
  {I J F G : ι → ℂ} {x y : Z s.K}

theorem fast_index (hi : Close s B I F x) (hj : Close s B J G y) (hx : x ≠ 0) :
    CFast s B (fun i => Pencil.index (I i) (J i)-Pencil.index (F i) (G i)) := by
  have hi' := (Close.refl (CRead.ofNat s 4) B).mul (hi.pow 3)
  have hj' := (Close.refl (CRead.ofNat s 27) B).mul (hj.pow 2)
  have hn : 4*x^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  refine CFast.cancel ?_ hi'.left hn
  apply (hj'.bound.sub (hi'.bound.mul (hj'.right.div hi'.right hn))).congr
  filter_upwards [hi'.left.nonzero hn,hi'.right.nonzero hn] with i ha hb
  unfold Pencil.index
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha,mul_div_cancel₀ _ hb]
  ring

variable {A : ι → Train} {J₀ : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}
  {n D h z : s.K}

def modelValue (m : Core ℝ) (r : Polar) := Pencil.index (modelI m r) (modelJ m r)

theorem model_accuracy (e : Epoch s A J₀ C) (p : Anchor s A J₀ m)
    (hw : ∀ᶠ i in s.u, Window (A i) (J₀ i) (T i) C)
    (M : Sample s (atPoint A T Θ) n m.H D m.P h z) :
    CFast s (Sharp.rate s A J₀ T) (fun i => S (atPoint A T Θ i) -
      modelValue (Sharp.start A J₀ i) (atPoint A T Θ i)) := by
  obtain ⟨hi,hj,_,_,hn⟩ := M.tide p.sweep (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  obtain ⟨h1,h2⟩ := coefficients e p hw M
  obtain ⟨_,hv,hw⟩ := read_models p M
  exact fast_index ⟨hi,((hv.pow 2).add (hv.mul hw)).add (hw.pow 2),h1⟩
    ⟨hj,(((hv.add hw).neg).mul hv).mul hw,h2⟩ hn

end
end Tidal.Latitude
