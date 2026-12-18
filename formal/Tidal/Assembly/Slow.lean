import Tidal.Assembly.Copies
import Tidal.Science.Slow

open Set Filter Topology Real
namespace Tidal.Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- One exceptional launch at every label. It is fixed by the local
expansion and does not change when the remote rate is varied. -/
def Exceptions (N : Assembly δ d C σ u S) :=
  (∀ (l : S) z, z ∈ Data.first d → ∃ x : Rider (Data.first d), x.x = z ∧
    ∀ c ε, Exceptional ((N.model c l).world ε).g (N.west l x)) ∧
  (∀ (m : S) z, z ∈ Data.second d → ∃ y : Rider (Data.second d), y.x = z ∧
    ∀ c (l : S), Exceptional ((N.model c l).world (m.val-l)).g (N.east m y))

theorem Aligned.exceptions (h : N.Aligned w) : N.Exceptions := by
  have aux (l : S) (z : ℝ) :
      ∃ v : Particle.Velocity, v.unit ∧
      ∀ (b : Logbook (u 0) C (Selection.record u l)),
        b.a = (N.model 0 l).f 0 ∧ b.θ 0 = z ∧ b.start = v →
        ∀ {g}, Actual g b → Exceptional g b := by
    let p := N.model 0 l
    have ha := p.experiment.base.1
    obtain ⟨v,hv,hm⟩ := exceptionalDirection
      (Data.tail p.setup.family p.selection.base ha) ha.start 0 z
    refine ⟨v,hv,?_⟩
    rintro b ⟨hb,hz,he⟩ g a
    have hs : ¬Instant.moving b.a.o 0 (b.θ 0) b.start := by rw [hb,hz,he]; exact hm
    obtain ⟨_,hr,hl,_⟩ := p.selection.law.control
    have hd := a.slowArea hs
    exact ⟨a,hs,hd,fun f _ => hd.digits hr hl f⟩
  constructor
  · intro l z hz
    obtain ⟨v,hv,ha⟩ := aux l z
    let x : Rider (Data.first d) := ⟨z,v,hz,hv⟩
    exact ⟨x,rfl,fun c ε => ha _ (h.here 0 l x) (h.west c l x ε).toActual⟩
  intro m z hz
  obtain ⟨v,hv,ha⟩ := aux m z
  let y : Rider (Data.second d) := ⟨z,v,hz,hv⟩
  have he := h.there 0 m 0 y
  rw [N.rate_zero] at he
  exact ⟨y,rfl,fun c l => ha _ he (h.east c l m y).toActual⟩

end Tidal.Letter.Assembly
