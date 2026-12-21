import Tidal.Replica.Rank
import Tidal.Insertion.Result

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

/-- A protected radial cylinder in the original coordinates. -/
def Cylinder (s : Model) (r : Reference) (E : ℝ) (J : Set ℝ) :=
  ∀ p : Point, E < p.1 → p.2 ∈ J → Copy s r (r.time p.1) p.2

def strip (E : ℝ) (J : Set ℝ) : Set Point := Ioi E ×ˢ J

theorem Represents.protected (h : Represents r G) (hf : Insertion.From E G s.g J) :
    Cylinder s r (max E (r.clock r.o.a)) J := by
  intro q hq hx
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  exact h.copy (r.time_mem _) (by rw [Reference.right h₂.le]; exact hf _ h₁.le _ hx)

theorem Represents.all (h : Represents r s.g) :
    Cylinder s r (r.clock r.o.a) univ := by
  intro q _ _
  exact h.copy (r.time_mem _) (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)

theorem Represents.tail {a : ℝ → ℝ} (h : Represents r G) (hf : Mosaic.Tail G s.g a) :
    ∀ᶠ t in atTop, Copy s r t (a (r.clock t)) := by
  filter_upwards [eventually_ge_atTop r.o.a,r.late.eventually hf] with t ht he
  exact h.copy ht he

theorem Cylinder.rank (h : Cylinder s r E J) (he : r.clock r.o.a ≤ E) (hj : IsOpen J) :
    Rigidity.Rank (strip E J) (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) := by
  have ho : IsOpen (strip E J) := isOpen_Ioi.prod hj
  have hi : strip E J ⊆ r.region s := by
    refine interior_maximal (fun z hz => ?_) ho
    exact ⟨he.trans_lt hz.1,h _ hz.1 hz.2⟩
  obtain ⟨V,hv,hv',hc,hr⟩ := r.rank s
  refine ⟨strip E J ∩ V,inter_subset_left,ho.inter hv',?_,fun z hz => hr z hz.2⟩
  intro z hz
  rw [mem_closure_iff_frequently]
  have hd := mem_closure_iff_frequently.mp (hc (hi hz))
  exact (hd.and_eventually (ho.mem_nhds hz)).mono fun _ ha => ⟨ha.2,ha.1⟩

theorem Represents.rank (h : Represents r s.g) :
    Rigidity.Rank (strip (r.clock r.o.a) univ)
      (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) :=
  (h.all (s := s)).rank le_rfl isOpen_univ

structure Typical (r : Reference) (P C : ℝ) (G : World) : Prop where
  represents : Represents r G
  survey : Generic.Survey r.o C
  off : ∀ x ∈ Ioo 0 P, sin (r.angle x) ≠ 0

theorem typical (h : Insertion.Source P G) : ∃ r C, Typical r P C G := by
  obtain ⟨o,κ,c,θ,L,F,C,W,hg,hw,_,ha,he⟩ := h.radial
  exact ⟨⟨o,κ,θ,F,c⟩,C,⟨L,W,hw,he⟩,hg,ha⟩

theorem split_rank {A d : ℝ} (h : Insertion.Split s.P A d W G s.g) :
    ∃ E ≥ A, Rigidity.Rank (strip E (Ioo (2*d) (s.P-2*d)))
      (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) := by
  obtain ⟨r,C,hr⟩ := typical h.reference
  obtain ⟨E,hE,hg,_⟩ := h.protects
  exact ⟨max E (r.clock r.o.a),hE.trans (le_max_left ..),
    (hr.represents.protected (s := s) (J := Ioo (2*d) (s.P-2*d))
      (fun t ht x hx => hg t ht x (Ioo_subset_Icc_self hx))).rank
      (le_max_right ..) isOpen_Ioo⟩

end
end Tidal.Replica
