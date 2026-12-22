module

public import ProofAtlas.FPP.Upper

/-! # Stability of finite graph costs with repeated traversals

A single changed bond can affect an arbitrary walk many times. We first
shorten the walk at that bond, then bound the total effect by induction
on the finite set of bonds. This avoids selecting a minimizer at ties.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {b : ℕ} {x y z : Vertex} {w v : Bond → ℝ≥0} {a c : ℝ≥0}

/-- Encoding the horizontal and vertical bonds by the smaller coordinate
at the varying endpoint and the common transverse coordinate. -/
def bondsIndex (b : ℕ) :=
  (Set.Ico (-(b : ℤ)) (b : ℤ) ×ˢ Set.Icc (-(b : ℤ)) (b : ℤ)) ×ˢ (univ : Set Bool)

def indexedBond (p : (ℤ × ℤ) × Bool) : Bond :=
  if p.2 then s((p.1.2, p.1.1), (p.1.2, p.1.1+1))
    else s((p.1.1, p.1.2), (p.1.1+1, p.1.2))

theorem boxEdges_subset (b : ℕ) : boxEdges b ⊆ indexedBond '' bondsIndex b := by
  rintro _ ⟨⟨r,s⟩, ⟨u,v⟩, hx, hy, hstep, rfl⟩
  simp only [radius, taxicab] at hx hy hstep
  have h : (r = u ∧ v = s+1) ∨ (r = u ∧ s = v+1) ∨
      (s = v ∧ u = r+1) ∨ (s = v ∧ r = u+1) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨((s,r),true), by simp [bondsIndex]; omega, rfl⟩
  · exact ⟨((v,r),true), by simp [bondsIndex]; omega, Sym2.eq_swap⟩
  · exact ⟨((r,s),false), by simp [bondsIndex]; omega, rfl⟩
  · exact ⟨((u,s),false), by simp [bondsIndex]; omega, Sym2.eq_swap⟩


theorem indexedBond_injective : Function.Injective indexedBond := by
  rintro ⟨⟨r,s⟩,d⟩ ⟨⟨u,v⟩,f⟩
  cases d <;> cases f <;> simp [indexedBond] <;> omega

theorem boxEdges_eq_image (b : ℕ) : boxEdges b = indexedBond '' bondsIndex b := by
  apply subset_antisymm (boxEdges_subset b)
  rintro _ ⟨⟨⟨r,s⟩,d⟩, hd, rfl⟩
  simp [bondsIndex] at hd
  cases d <;> simp only [indexedBond, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨(r,s), (r+1,s), by simp [radius]; omega, by simp [radius]; omega,
      by simp [taxicab], rfl⟩
  · exact ⟨(s,r), (s,r+1), by simp [radius]; omega, by simp [radius]; omega,
      by simp [taxicab], rfl⟩

theorem boxEdges_ncard (b : ℕ) : (boxEdges b).ncard = countFormula b := by
  rw [boxEdges_eq_image, Set.ncard_image_of_injective _ indexedBond_injective, bondsIndex,
    Set.ncard_prod, Set.ncard_prod, Set.ncard_univ]
  have h1 : (Ico (-(b : ℤ)) (b : ℤ)).ncard = 2*b := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
    omega
  have h2 : (Icc (-(b : ℤ)) (b : ℤ)).ncard = 2*b+1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [h1, h2, Nat.card_eq_fintype_card, Fintype.card_bool, countFormula]
  ring

theorem countFormula_pos (b : ℕ) (hb : 0 < b) : 0 < countFormula b := by
  unfold countFormula
  positivity

theorem Trip.start (h : Trip b w x y c) : radius x ≤ b := by
  induction h with
  | stay h => exact h
  | step h _ _ => exact h
  | append _ _ ih _ => exact ih

theorem Trip.finish (h : Trip b w x y c) : radius y ≤ b := h.reverse.start

/-- A shortening either avoids any extra cost, or cuts the walk into two
pieces linked by exactly one use of the exceptional edge. -/
def Cut (b : ℕ) (v w : Bond → ℝ≥0) (e : Bond) (x y : Vertex) (c : ℝ≥0) : Prop :=
  (∃ d, Trip b w x y d ∧ d ≤ c) ∨
  ∃ u t d₁ d₂, Trip b w x u d₁ ∧ Trip b w t y d₂ ∧
    taxicab u t = 1 ∧ s(u,t) = e ∧ d₁ + v e + d₂ ≤ c

variable {e : Bond}

theorem Cut.append (h₁ : Cut b v w e x y a) (h₂ : Cut b v w e y z c) :
    Cut b v w e x z (a+c) := by
  rcases h₁ with ⟨f, hf, hfa⟩ | ⟨u,t,i,j,hi,hj,hadj,he,hij⟩ <;>
    rcases h₂ with ⟨g, hg, hgc⟩ | ⟨p,q,k,l,hk,hl,hpq,he',hkl⟩
  · exact .inl ⟨_, hf.append hg, add_le_add hfa hgc⟩
  · exact .inr ⟨p,q,_,_,hf.append hk,hl,hpq,he',
      by simpa only [add_assoc] using add_le_add hfa hkl⟩
  · exact .inr ⟨u,t,_,_,hi,hj.append hg,hadj,he,
      by simpa only [add_assoc] using add_le_add hij hgc⟩
  · have h1 : i + v e ≤ a := (le_add_of_nonneg_right zero_le).trans hij
    have h2 : l ≤ c := (le_add_of_nonneg_left zero_le).trans hkl
    rcases Sym2.eq_iff.mp (he.trans he'.symm) with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact .inr ⟨u,t,_,_,hi,hl,hadj,he,add_le_add h1 h2⟩
    · exact .inl ⟨_, hi.append hl, add_le_add ((le_add_of_nonneg_right zero_le).trans h1) h2⟩

theorem Trip.cut (h : Trip b v x y c) (hvw : ∀ e' ∈ boxEdges b, e' ≠ e → w e' ≤ v e') :
    Cut b v w e x y c := by
  induction h with
  | stay hx => exact .inl ⟨_, Trip.stay hx, le_rfl⟩
  | @step x y hx hy hxy =>
    by_cases he : s(x,y) = e
    · exact .inr ⟨x, y, _, _, Trip.stay hx, Trip.stay hy, hxy, he, by simp [he]⟩
    · exact .inl ⟨_, Trip.step hx hy hxy, hvw _ ⟨x, y, hx, hy, hxy, rfl⟩ he⟩
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂

theorem Trip.adjust_one (h : Trip b v x y c) (hvw : ∀ e' ∈ boxEdges b, e' ≠ e → w e' ≤ v e')
    (he : w e ≤ v e + a) :
    ∃ d, Trip b w x y d ∧ d ≤ c + a := by
  rcases h.cut hvw with ⟨d,hd,hdc⟩ | ⟨u,t,i,j,hi,hj,hadj,hedge,hij⟩
  · exact ⟨d, hd, hdc.trans (le_add_of_nonneg_right zero_le)⟩
  · refine ⟨_, (hi.append (Trip.step hi.finish hj.start hadj)).append hj, ?_⟩
    rw [hedge]
    calc
      _ ≤ i + (v e + a) + j := by gcongr
      _ = i + v e + j + a := by ac_rfl
      _ ≤ c + a := add_le_add_left hij _

theorem Trip.adjust_finset (h : Trip b v x y c) (s : Finset Bond)
    (hvw : ∀ e ∈ boxEdges b, e ∉ s → w e ≤ v e)
    (he : ∀ e ∈ s, w e ≤ v e + a) :
    ∃ d, Trip b w x y d ∧ d ≤ c + ↑s.card * a := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    obtain ⟨d,hd,hc⟩ := h.compare (v := w) (a := 1) (fun e hmem ↦ by
      rw [one_mul]
      exact hvw _ hmem (Finset.notMem_empty _))
    exact ⟨_, hd, by simpa using hc⟩
  | @insert e s hne ih =>
    let u := Function.update w e (v e)
    have h₁ (e' : Bond) (hm : e' ∈ boxEdges b) (hs : e' ∉ s) : u e' ≤ v e' := by
      by_cases h' : e' = e
      · simp [u,h']
      · rw [show u e' = w e' from Function.update_of_ne h' _ _]
        exact hvw _ hm (by simp [h',hs])
    have h₂ (e' : Bond) (hs : e' ∈ s) : u e' ≤ v e' + a := by
      have h' : e' ≠ e := by rintro rfl; contradiction
      rw [show u e' = w e' from Function.update_of_ne h' _ _]
      exact he _ (Finset.mem_insert_of_mem hs)
    obtain ⟨d,hd,hc⟩ := ih h₁ h₂
    have h₃ (e' : Bond) (_ : e' ∈ boxEdges b) (h' : e' ≠ e) : w e' ≤ u e' := by
      exact (Function.update_of_ne h' _ _).ge
    have h₄ : w e ≤ u e + a := by simpa [u] using he _ (Finset.mem_insert_self e s)
    obtain ⟨f,hf,hfd⟩ := hd.adjust_one h₃ h₄
    refine ⟨f, hf, hfd.trans ?_⟩
    rw [Finset.card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact add_le_add_left hc _

/-- The one-sided perturbation estimate at all weights, including zero. -/
theorem boxTime_error (hb : radius z + 2 ≤ b)
    (h : ∀ e ∈ boxEdges b, w e ≤ v e + a) :
    boxTime b z w ≤ boxTime b z v + ↑(countFormula b) * a := by
  rw [← tsub_le_iff_right]
  apply le_csInf (trip_nonempty hb v)
  intro c hc
  obtain ⟨d,hd,hdc⟩ := Trip.adjust_finset hc (w := w) (a := a) (boxEdges_finite b).toFinset
    (by simp; tauto) (by simpa using h)
  rw [tsub_le_iff_right]
  refine (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hd).trans ?_
  rwa [← boxEdges_ncard, Set.ncard_eq_toFinset_card _ (boxEdges_finite b)]

theorem boxTime_monotone (hb : radius z + 2 ≤ b)
    (h : ∀ e ∈ boxEdges b, w e ≤ v e) :
    boxTime b z w ≤ boxTime b z v := by
  simpa using boxTime_error (a := 0) hb (w := w) (v := v) (by simpa using h)

end ProofAtlas.FPP.Lattice
