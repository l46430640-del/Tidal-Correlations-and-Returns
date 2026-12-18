import Tidal.Sheets.Implicit

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! The strict chord estimate implies only a weak derivative bound.
The nonzero derivative in the two null directions rules out equality. -/

variable {a : Train} {j : ℕ} {δ x r d : ℝ} {b : Bool}

theorem tangent {L : ℝ × ℝ →L[ℝ] ℝ} (hl : ∀ v : ℝ, |v| ≤ 1 → L (r*v,1) ≠ 0)
    (hz : L (1,d) = 0) : |r*d| < 1 := by
  by_contra! h
  have hp : 0 < |r*d| := zero_lt_one.trans_le h
  have hv : |1/(r*d)| ≤ 1 := by rw [abs_div,abs_one,div_le_one hp]; exact h
  apply hl _ hv
  have hh := mul_ne_zero_iff.mp (abs_pos.mp hp)
  have he : (r*(1/(r*d)),(1:ℝ)) = d⁻¹ • ((1:ℝ),d) := by
    ext <;> simp [hh.2]
    field_simp [hh.1]
  rw [he,map_smul,hz,smul_zero]

theorem spacelike (h : Verified a j δ) (p : present a j b) (hx : δ < |sin x|) :
    ContDiffAt ℝ ∞ (graph a j b) x ∧ |deriv (graph a j b) x| < 1 := by
  have ht := (start_le _ _).trans_lt (interior h p hx.le).1
  have he := occurrence h p hx.le
  have hi := (h.point _ _ 0 he.1 hx.le (by simp)).1
  have hf := ((smooth_time h p hx).differentiableAt (by simp)).hasDerivAt
  have hd : HasDerivAt (fun u => channel a.o (u,time a j b u))
      (gradient a.o (time a j b x) x (1,deriv (time a j b) x)) x :=
    ((regular_channel ht hi).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun u => (u,time a j b u)) x ((hasDerivAt_id x).prodMk hf)
  have hz := hd.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [continuous_sin.abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact (occurrence h p hy.le).2.1))
  refine ⟨smooth h p hx,?_⟩
  change |deriv (epoch a.o ∘ time a j b) x| < 1
  rw [((depoch ht.le).comp x hf).deriv]
  exact tangent (fun _ hv => timelike h hx.le ht he hv) hz

end
end Tidal.Sheets
