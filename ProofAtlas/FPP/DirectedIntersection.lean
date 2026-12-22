module

public import ProofAtlas.FPP.Oriented

/-!
# Crossing, splitting, and reflection of directed open paths

The first coordinate of a forward step changes by either zero or one.
Consequently two paths which reverse their horizontal order at common
initial and terminal times must meet at a vertex.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProofAtlas.FPP.Lattice.Oriented

variable {x y u v : Vertex} {w : Environment}

theorem Reach.eq_of_time_eq (h : Reach w x y) (ht : time x = time y) : x = y := by
  have hc := h.coordinates
  unfold time at ht
  exact Prod.ext (by omega) (by omega)

theorem Reach.splitAt (h : Reach w x y) {t : ℤ} (h₁ : time x ≤ t) (h₂ : t ≤ time y) :
    ∃ z, time z = t ∧ Reach w x z ∧ Reach w z y := by
  induction h with
  | refl => exact ⟨x, le_antisymm h₁ h₂, .refl, .refl⟩
  | @step p q h hd ht ho ih =>
    rcases h₂.eq_or_lt with e | he
    · exact ⟨q,e.symm,h.step hd ht ho,.refl⟩
    obtain ⟨z,hz,hxz,hzp⟩ := ih (by omega)
    exact ⟨z,hz,hxz,hzp.step hd ht ho⟩

theorem Reach.meet (h : Reach w x y) (g : Reach w u v)
    (ht : time x = time u) (ht' : time y = time v) (h₁ : x.1 ≤ u.1) (h₂ : v.1 ≤ y.1) :
    ∃ z, Reach w x z ∧ Reach w u z ∧ Reach w z y ∧ Reach w z v := by
  induction h generalizing v with
  | refl =>
    have e := g.eq_of_time_eq (ht.symm.trans ht')
    subst v
    have ex : x = u := by unfold time at ht; exact Prod.ext (by omega) (by omega)
    subst u
    exact ⟨x,.refl,.refl,.refl,.refl⟩
  | @step p q h hd hs ho ih =>
    rcases h₂.eq_or_lt with e | he
    · have ev : v = q := by unfold time at ht'; exact Prod.ext e (by omega)
      subst v
      exact ⟨q,h.step hd hs ho,g,.refl,.refl⟩
    cases g with
    | refl =>
      have := h.time_le
      omega
    | @step r s g gd gs go =>
      have hr : r.1 ≤ p.1 := by
        unfold taxicab at hd gd
        unfold time at hs gs
        omega
      obtain ⟨z,hxz,huz,hzp,hzr⟩ := ih g (by omega) hr
      exact ⟨z,hxz,huz,hzp.step hd hs ho,hzr.step gd gs go⟩

theorem Reach.intersect (h : Reach w x y) (g : Reach w u v)
    (ht : time x = time u) (ht' : time y = time v) (h₁ : x.1 ≤ u.1) (h₂ : v.1 ≤ y.1) :
    Reach w x v ∧ Reach w u y := by
  obtain ⟨_,hx,hu,hy,hv⟩ := h.meet g ht ht' h₁ h₂
  exact ⟨hx.trans hv,hu.trans hy⟩

def reflect (w : Environment) : Environment := w ∘ reindex (frame 0 true false)

@[simp] theorem reflect_apply (w : Environment) (x y : Vertex) :
    reflect w s(x,y) = w s(x.swap,y.swap) := by
  change w s(frame 0 true false x, frame 0 true false y) = _
  simp [frame, Prod.swap]

@[simp] theorem reflect_reflect (w : Environment) : reflect (reflect w) = w := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp

@[simp] theorem time_swap (x : Vertex) : time x.swap = time x :=
  add_comm _ _

theorem Reach.reflect (h : Reach w x y) : Reach (Oriented.reflect w) x.swap y.swap := by
  induction h with
  | refl => exact .refl
  | @step p q h hd ht ho ih =>
    refine ih.step ?_ ?_ ?_
    · simpa [taxicab, Nat.add_comm] using hd
    · simpa using ht
    · simpa using ho

@[simp] theorem reach_reflect_iff :
    Reach (reflect w) x.swap y.swap ↔ Reach w x y :=
  ⟨fun h => by simpa using h.reflect, Reach.reflect⟩

theorem reflect_preserving (ν : ProbabilityMeasure ℝ≥0) :
    MeasurePreserving reflect (field ν) (field ν) :=
  ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Bond => ν.toMeasure)
      (reindex (frame 0 true false)).injective⟩

end ProofAtlas.FPP.Lattice.Oriented
