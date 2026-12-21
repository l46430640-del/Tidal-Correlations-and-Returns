import Tidal.Paths.Delay
import Tidal.Paths.Graph

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

def smooth (A B K δ : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  average A B δ f (start A K δ t)

def derivative (A K δ : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  let i := start A K δ t
  (f (i+δ)-f i)/δ*factor A K δ t

variable {s : Model}

theorem Short.sub (h : Short A B K δ) (ht : t ∈ Icc A B) :
    Icc (start A K δ t) (start A K δ t+δ) ⊆ Icc A B :=
  Icc_subset_Icc (h.window ht).1 (h.window ht).2

theorem Short.average (h : Short A B K δ) (ht : t ∈ Icc A B)
    (hf : ContinuousOn f (Icc A B)) :
    ∃ j ∈ Icc (start A K δ t) (start A K δ t+δ), smooth A B K δ f t = f j :=
  sample hf h.width (h.window ht).1 (h.window ht).2

theorem Short.diff (h : Short A B K δ) (hf : ContinuousOn f (Icc A B))
    (ht : t ∈ Icc A B) :
    HasDerivAt (smooth A B K δ f) (derivative A K δ f t) t :=
  (slope hf h.width.le (h.window ht).1 (h.window ht).2).comp t (delay ..)

theorem Short.regular (h : Short A B K δ) (hf : ContinuousOn f (Icc A B)) :
    ContinuousOn (derivative A K δ f) (Icc A B) := by
  have hc : Continuous (start A K δ) := continuous_iff_continuousAt.mpr
    fun t => (delay A K δ t).continuousAt
  have hh : Continuous (factor A K δ) := by unfold factor lag; fun_prop
  have hd (t : ℝ) : start A K δ t ≤ start A K δ t+δ := le_add_of_nonneg_right h.width.le
  have hi := hf.comp (hc.add continuous_const).continuousOn
    (show MapsTo (fun t => start A K δ t+δ) (Icc A B) (Icc A B)
      from fun t ht => h.sub ht (right_mem_Icc.mpr (hd t)))
  have hj := hf.comp hc.continuousOn (fun t ht => h.sub ht (left_mem_Icc.mpr (hd t)))
  exact ((hi.sub hj).div_const δ).mul hh.continuousOn

theorem Graph.converges (h : Graph s A B M x τ) (hp : 0 < K) (hs : 1 ≤ K*(B-A))
    (ht : t ∈ Icc A B) :
    Tendsto (fun δ => smooth A B K δ τ t) (𝓝[>] (0:ℝ)) (𝓝 (τ t)) := by
  have hl : Tendsto (fun δ => M*lag A K δ t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [lag,id_eq,zero_mul,mul_zero] using
      ((continuousAt_id (x := (0:ℝ))).tendsto.mul_const (exp (K*(t-A))) |>.const_mul M
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hl
  filter_upwards [short hp hs] with δ hd
  obtain ⟨j,hj,he⟩ := hd.average ht h.cont.2
  rw [he]
  exact (h.slope j (hd.sub ht hj) t ht).2.trans
    (mul_le_mul_of_nonneg_left (hd.near ht hj) h.pos.le)

end
end Tidal.Paths
