module

public import ProofAtlas.FPP.Rounding
public import ProofAtlas.FPP.Lower

/-!
# Finite rational probabilities and upper entries on the listed rows

The product law on a finite graph collapses to an exact sum over
assignments of mesh weights. Shortest-path costs on the mesh are
attained because every path has cost in the same discrete semigroup.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Rounding

variable {ι : Type} [Fintype ι] {n b : ℕ} {π : normalizedLaws} {z : Vertex}

theorem mesh_finite (n : ℕ) : (mesh n).Finite :=
  (Finset.finite_toSet _).biUnion fun _ _ => finite_singleton _

def assignments (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℝ≥0) :=
  (Set.Finite.pi (t := fun _ : ι => mesh n) (fun _ => mesh_finite n)).toFinset

theorem mem_assignments (w : ι → ℝ≥0) :
    w ∈ assignments ι n ↔ ∀ i, w i ∈ mesh n := by
  simp [assignments, Set.mem_pi]

theorem assignment_sum (hπ : IsRow n π) (f : (ι → ℝ≥0) → ℝ≥0) :
    (∫⁻ w, ↑(f w) ∂Measure.pi (fun _ : ι => π.val.toMeasure)).toReal =
    ∑ w ∈ assignments ι n, (f w : ℝ) * ∏ i, (π.val {w i} : ℝ) := by
  let μ := Measure.pi (fun _ : ι => π.val.toMeasure)
  have hs : μ (assignments ι n : Set (ι → ℝ≥0)) = 1 := by
    simp only [μ, assignments, Set.Finite.coe_toFinset, Measure.pi_pi, hπ.1, Finset.prod_const_one]
  have he : μ.restrict (assignments ι n : Set (ι → ℝ≥0)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      ((prob_compl_eq_zero_iff ((assignments ι n).finite_toSet.measurableSet)).mpr hs))
  change (∫⁻ w, ↑(f w) ∂μ).toReal = _
  rw [← he, lintegral_finset, ENNReal.toReal_sum (by intros; finiteness)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, show μ {w} = _ from Measure.pi_singleton _ w,
    ENNReal.toReal_prod]
  congr 1

theorem assignment_rational (hπ : IsRow n π) (f : (ι → ℝ≥0) → ℝ≥0)
    (hf : ∀ w ∈ assignments ι n, ∃ r : ℚ, (r : ℝ) = f w) :
    ∃ r : ℚ, (r : ℝ) =
      (∫⁻ w, ↑(f w) ∂Measure.pi (fun _ : ι => π.val.toMeasure)).toReal := by
  classical
  rw [assignment_sum hπ]
  have hatom (a : ℝ≥0) (ha : a ∈ mesh n) : ∃ r : ℚ, (r : ℝ) = π.val {a} := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp ha
    obtain ⟨k, hk⟩ := hπ.2 i (Finset.mem_Icc.mp hi).2
    refine ⟨(k : ℚ) / (n : ℚ)^8, ?_⟩
    rw [mem_singleton_iff.mp hi', hk]
    push_cast
    rfl
  choose! p hp using hatom
  choose! q hq using hf
  refine ⟨∑ w ∈ assignments ι n, q w * ∏ i, p (w i), ?_⟩
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Rat.cast_mul, hq w hw, Rat.cast_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hp _ ((mem_assignments w).mp hw i)

theorem local_rational (hπ : IsRow n π) {S : Set Bond} {E : Set (Bond → ℝ≥0)}
    (hS : S.Finite) (h : localEvent S E) : ∃ r : ℚ, (r : ℝ) = (field π.val E).toReal := by
  classical
  let : Fintype S := hS.fintype
  obtain ⟨A, hA, hE⟩ := h.factor
  let μ := Measure.pi (fun _ : S => π.val.toMeasure)
  have hp : HasLaw (fun w (e : S) => w e) μ (field π.val) :=
    ((field_indep π.val).precomp (Subtype.val_injective (p := fun e => e ∈ S))).hasLaw_pi
      (μ := fun _ => π.val.toMeasure) (fun e => field_eval π.val e)
  have hm : field π.val E = μ A := by
    rw [hE]
    exact hp.measure_eq (p := fun w => w ∈ A) hA
  rw [hm]
  let f := A.indicator (fun _ => (1 : ℝ≥0))
  have he : (∫⁻ w, ↑(f w) ∂μ) = μ A := by
    simp only [f, ENNReal.coe_indicator, ENNReal.coe_one, lintegral_indicator hA,
      setLIntegral_one]
  rw [← he]
  refine assignment_rational hπ f fun w _ => ?_
  by_cases hw : w ∈ A
  · exact ⟨1, by simp [f, hw]⟩
  · exact ⟨0, by simp [f, hw]⟩

theorem crossing_rational (hπ : IsRow n π) (H ℓ : ℕ) (q : Plane →ₗ[ℝ] ℝ) (δ : ℝ) :
    ∃ r : ℚ, (r : ℝ) = (field π.val (crossing H ℓ q δ)).toReal := by
  simpa only [badCell_measure] using local_rational hπ
    (bondsIn_finite (enlarged_finite _ _ _)) (badCell_local H ℓ q δ 0)

theorem threshold_rational (H : ℕ) (a δ : ℝ) :
    ↑(((4 * Fintype.card (Colors H) : ℚ)⁻¹) ^ exponent H a δ) =
      (threshold H a δ).toReal := by
  unfold threshold
  generalize Fintype.card (Colors H) = D
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_mul]
  push_cast
  norm_num

private theorem trip_discrete {w : boxEdges b → ℝ≥0} (hw : w ∈ assignments _ n)
    {u v : Vertex} {t : ℝ≥0} (h : Trip b (extend w) u v t) :
    ∃ i : ℕ, t = (i : ℝ≥0) / n := by
  induction h with
  | stay => exact ⟨0, by simp⟩
  | @step x y hx hy hxy =>
    have he : s(x,y) ∈ boxEdges b := ⟨x,y,hx,hy,hxy,rfl⟩
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp ((mem_assignments w).mp hw ⟨_, he⟩)
    exact ⟨i, by simpa [extend, he] using mem_singleton_iff.mp hi⟩
  | append _ _ h₁ h₂ =>
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    exact ⟨i+j, by rw [hi, hj, Nat.cast_add, add_div]⟩

theorem finiteTime_discrete (hb : radius z + 2 ≤ b)
    {w : boxEdges b → ℝ≥0} (hw : w ∈ assignments _ n) :
    ∃ i : ℕ, finiteTime b z w = (i : ℝ≥0) / n ∧ Trip b (extend w) 0 z ((i : ℝ≥0) / n) := by
  classical
  have hex : ∃ i : ℕ, Trip b (extend w) 0 z ((i : ℝ≥0) / n) := by
    obtain ⟨t, ht⟩ := trip_nonempty hb (extend w)
    obtain ⟨i, rfl⟩ := trip_discrete hw ht
    exact ⟨i, ht⟩
  refine ⟨Nat.find hex, le_antisymm ?_ ?_, Nat.find_spec hex⟩
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ (Nat.find_spec hex)
  · refine le_csInf (trip_nonempty hb _) ?_
    intro t ht
    obtain ⟨i, rfl⟩ := trip_discrete hw ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' hex ht)) zero_le

theorem finiteMean_rational (hπ : IsRow n π) (hb : radius z + 2 ≤ b) :
    ∃ r : ℚ, (r : ℝ) = finiteMean b z π := by
  refine assignment_rational hπ (finiteTime b z) fun w hw => ?_
  obtain ⟨i, hi, _⟩ := finiteTime_discrete hb hw
  exact ⟨(i : ℚ)/n, by rw [hi]; push_cast; rfl⟩

theorem upper_rational (hn : 0 < n) (hπ : IsRow n π) (p : Grid n) :
    ∃ r : ℚ, (r : ℝ) = upper π (direction hn p) n := by
  rcases upper_attained π (direction hn p) n with h | ⟨⟨z,b⟩, hp, h⟩
  · exact ⟨1458, by rw [h]; norm_num⟩
  obtain ⟨r, hr⟩ := finiteMean_rational hπ (show radius z + 2 ≤ b from hp.2.1)
  let d (x y : ℤ) := |(x : ℚ)/n - (radius z : ℚ)⁻¹ * y|
  refine ⟨r / radius z + 1458 * max (d p.1.1.val z.1) (d p.1.2.val z.2) +
    (1 + 2*1458) * countFormula b / n, ?_⟩
  rw [← h]
  simp [d, candidate, graphBound, penalty, direction, ray, point, dist_eq_norm, Prod.norm_def,
    Real.norm_eq_abs, hr]

end Rounding
end ProofAtlas.FPP.Lattice
