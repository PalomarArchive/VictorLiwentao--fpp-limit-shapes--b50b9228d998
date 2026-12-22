module

public import ProofAtlas.FPP.Contour

/-!
# Positive oriented survival from a joint failure bound
A closed contour of length m crosses m/2 distinct outward bonds in the
forward directions, all of which must fail. There are at most 4^m words.
Only outer probabilities are needed for these estimates.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory
open scoped ENNReal

namespace Contour

open Side

variable {m : ℕ} {a : Word m} {g : Signal → Prop}

def marks (a : Word m) : Finset ℕ := (Finset.range m).filter fun i => dir a i = n ∨ dir a i = w

def orient (u : Dart) : Signal := (inner u.1 u.2,decide (u.2 = n))

def faults (a : Word m) : Finset Signal := (marks a).image fun i => orient (dart a i)

theorem forward {u : Dart} (h : u.2 = n ∨ u.2 = w) :
    outer u.1 u.2 = (orient u).1 + move (orient u).2 := by
  obtain ⟨⟨x,y⟩,d⟩ := u
  change d = n ∨ d = w at h
  rcases h with rfl|rfl <;> simp [orient,move,inner,outer]

theorem orient_injective {u v : Dart} (hu : u.2 = n ∨ u.2 = w)
    (hv : v.2 = n ∨ v.2 = w) (he : orient u = orient v) : u = v := by
  obtain ⟨⟨x,y⟩,d⟩ := u
  obtain ⟨⟨r,t⟩,b⟩ := v
  change d = n ∨ d = w at hu
  change b = n ∨ b = w at hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [orient,inner]

theorem marks_twice (h : pos a m = 0) : 2 * (marks a).card = m := by
  let F := fun i => (pos a i).2 - (pos a i).1
  have ht : ∑ i ∈ Finset.range m, (F (i+1) - F i) = 0 := by
    rw [Finset.sum_range_sub]
    simp [F,h,pos]
  have he (i : ℕ) : F (i+1) - F i =
      2 * (if dir a i = n ∨ dir a i = w then 1 else 0) - 1 := by
    unfold F
    rw [pos]
    cases dir a i <;> simp [step]
  simp_rw [he] at ht
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at ht
  unfold marks
  exact_mod_cast sub_eq_zero.mp ht

theorem faults_twice {C : Set Vertex} (h : Circuit C a) : 2 * (faults a).card = m := by
  rw [faults, Finset.card_image_iff.mpr ?_]
  · exact marks_twice h.1
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact h.2.1 (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (orient_injective hi' hj' he)

theorem faults_bad (h : Circuit {x | Reach g x} a) : ∀ u ∈ faults a, ¬ g u := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  have hh := h.2.2 i (Finset.mem_range.mp hi)
  intro hg
  apply hh.2
  rw [forward (u:=dart a i) hi']
  exact Reach.step hh.1 hg

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (G : Signal → Set Ω)

def fails (G : Signal → Set Ω) (a : Word m) : Set Ω :=
  if 2 * (faults a).card = m then ⋂ u ∈ faults a, (G u)ᶜ else ∅

omit [IsProbabilityMeasure μ] in
theorem fails_le (h : ∀ S : Finset Signal, μ (⋂ u ∈ S, (G u)ᶜ) ≤
    ((16:ℝ≥0∞)⁻¹)^(2*S.card)) (m : ℕ) :
    μ (⋃ a : Word m, fails G a) ≤ ((4:ℝ≥0∞)⁻¹)^m := by
  have hh (a : Word m) : μ (fails G a) ≤ ((16:ℝ≥0∞)⁻¹)^m := by
    unfold fails
    split_ifs with ha
    · exact (h _).trans_eq (by rw [ha])
    · simp
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum hh).trans
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : Fintype.card (Word m) = 4^m := by simp [Word,card_side]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left'
  rw [show (16:ℝ≥0∞) = 4*4 by norm_num, ENNReal.mul_inv
    (.inl (by norm_num)) (.inl ENNReal.ofNat_ne_top), ENNReal.mul_inv_cancel_left
    (by norm_num) ENNReal.ofNat_ne_top]

theorem series_lt : ∑' i : ℕ, ((4:ℝ≥0∞)⁻¹)^(i+1) < 1 := by
  have h (i : ℕ) : ((4:ℝ≥0∞)⁻¹)^(i+1) ≤ ((2:ℝ≥0∞)⁻¹)^i * 4⁻¹ := by
    rw [pow_succ]
    exact mul_le_mul_left (pow_le_pow_left' (ENNReal.inv_le_inv.mpr (by norm_num)) _) _
  apply (ENNReal.tsum_le_tsum h).trans_lt
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- The oriented bond criterion. Independent bond success probability
1−2⁻⁸ suffices. No independence is required beyond the displayed bound. -/
theorem bond_peierls (h : ∀ S : Finset Signal, μ (⋂ u ∈ S, (G u)ᶜ) ≤
    ((16:ℝ≥0∞)⁻¹)^(2*S.card)) :
    0 < μ {ω | ∀ n : ℕ, ∃ x, Reach (fun u => ω ∈ G u) x ∧ x.1+x.2 = n} := by
  let E := {ω | ∀ n : ℕ, ∃ x, Reach (fun u => ω ∈ G u) x ∧ x.1+x.2 = n}
  have hsub : Eᶜ ⊆ ⋃ i : ℕ, ⋃ a : Word (i+1), fails G a := by
    intro ω hω
    obtain ⟨m,hm,a,ha⟩ := reach_circuit (g:=fun u => ω ∈ G u) hω
    cases m with
    | zero => omega
    | succ m =>
      refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨a, ?_⟩⟩
      rw [fails, ite_eq_left (faults_twice ha)]
      exact mem_iInter₂.mpr (faults_bad ha)
  have hlt : μ Eᶜ < 1 := (measure_mono hsub).trans_lt
    ((measure_iUnion_le _).trans_lt
      ((ENNReal.tsum_le_tsum fun i => fails_le μ G h (i+1)).trans_lt series_lt))
  change 0 < μ E
  by_contra! hz
  have hh : 1 ≤ μ E + μ Eᶜ := by
    simpa using measure_union_le (μ:=μ) E Eᶜ
  rw [le_zero_iff.mp hz, zero_add] at hh
  exact hlt.not_ge hh

end Contour

theorem contourRate_pos : 0 < contourRate := by
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))

theorem contourRate_le : contourRate ≤ 1 := by
  unfold contourRate
  exact pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num))

/-- Site version allowing dependencies between good blocks. Each site
is the tail of at most two distinct forward bonds. -/
theorem peierls {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Vertex → Set Ω) (h : ∀ S : Finset Vertex, μ (⋂ x ∈ S, (G x)ᶜ) ≤ contourRate ^ S.card) :
    0 < μ {ω | ∀ n : ℕ, ∃ x, GoodReach (fun z => ω ∈ G z) x ∧ x.1+x.2 = n} := by
  let F := fun u : Contour.Signal => G u.1
  have hF (S : Finset Contour.Signal) :
      μ (⋂ u ∈ S, (F u)ᶜ) ≤ ((16:ℝ≥0∞)⁻¹)^(2*S.card) := by
    let T := S.image Prod.fst
    have hsub : S ⊆ T ×ˢ (Finset.univ : Finset Bool) := by
      intro u hu
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
    have hcard : S.card ≤ T.card * 2 := (Finset.card_le_card hsub).trans_eq (by simp)
    have hh : (⋂ u ∈ S, (F u)ᶜ) ⊆ ⋂ x ∈ T, (G x)ᶜ := by
      intro ω hω
      apply mem_iInter₂.mpr
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact mem_iInter₂.mp hω u hu
    apply ((measure_mono hh).trans (h T)).trans
    rw [contourRate, ← pow_mul]
    refine (pow_le_pow_left' (ENNReal.inv_le_inv.mpr (show (16:ℝ≥0∞) ≤ 32 by norm_num)) _).trans ?_
    exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr (by norm_num)) (by omega)
  apply (Contour.bond_peierls μ F hF).trans_le
  apply measure_mono
  intro ω hω n
  obtain ⟨x,hx,ht⟩ := hω n
  exact ⟨x, Contour.site_iff.mp hx, ht⟩

end ProofAtlas.FPP.Lattice
