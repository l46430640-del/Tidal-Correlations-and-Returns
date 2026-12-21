import Tidal.Surge.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}

/-- A small density makes the ratio of twist and wave energies
pay for the entire future logarithmic decrease of the density. -/
theorem twist_ratio (ht : o.a ≤ t) (h : 4*o.n t ≤ o.h t) :
    ∃ z, HasDerivAt (fun u => o.φ u/o.e u) z t ∧ 4*z ≤ (-o.φ t/2)/o.n t := by
  have he := positive ht
  have hn := o.npos ht
  have hp := o.φpos ht
  have hf : HasDerivAt o.φ ((4*o.n t-2*o.h t)*o.φ t) t := (o.flow _ ht).hφ
  refine ⟨_,hf.div (o.de ht) he.ne',?_⟩
  have hj : o.j t^2 ≤ o.e t := le_add_of_nonneg_left (sq_nonneg _)
  have hl : o.e t ≤ 4*o.n t*o.h t := by
    linarith only [o.constraint ht,hp,sq_nonneg (o.n t)]
  calc
    _ ≤ -2*o.h t*(o.φ t/o.e t) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h he.le,mul_le_mul_of_nonneg_left hj hn.le]
    _ ≤ _ := by field_simp; linarith only [hl]

theorem density_kept (ht : o.a ≤ t) (hu : t ≤ u)
    (h : ∀ z ∈ Icc t u, 4*o.n z ≤ o.h z) :
    log (o.n t)-4*(o.φ t/o.e t) ≤ log (o.n u) := by
  have hb := deriv_compare (f := fun z => 4*(o.φ z/o.e z)) (g := fun z => log (o.n z))
    hu fun v hv => by
      have ha := ht.trans hv.1
      obtain ⟨z,hz,he⟩ := twist_ratio ha (h _ hv)
      exact ⟨_,_,hz.const_mul _,(o.flow _ ha).hn.log (o.npos ha).ne',he⟩
  linarith only [hb,div_pos (o.φpos (ht.trans hu)) (positive (ht.trans hu))]

theorem recurrent (o : Orbit) : ∃ᶠ t in atTop, o.h t^2 < 2*o.e t := by
  intro h
  have hs := thin (o := o) (by simpa only [not_lt] using h)
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and hs)
  let c := log (o.n b)-4*(o.φ b/o.e b)
  obtain ⟨v,hv,h₀⟩ := ((eventually_ge_atTop b).and
    (o.h_zero.eventually (gt_mem_nhds (exp_pos c)))).exists
  have hl : c ≤ log (o.n v) := density_kept (hb b le_rfl).1 hv fun _ hz => (hb _ hz.1).2
  have he := exp_le_exp.mpr hl
  rw [exp_log (o.npos (hb v hv).1)] at he
  exact not_lt_of_ge (he.trans (o.n_lt (hb v hv).1).le) h₀

end
end Tidal.Surge
