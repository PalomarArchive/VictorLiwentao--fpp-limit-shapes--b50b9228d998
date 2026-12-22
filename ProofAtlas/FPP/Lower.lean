module

public import ProofAtlas.FPP.Support
public import ProofAtlas.FPP.Interior
public import ProofAtlas.FPP.Certificate

/-!
# Exact finite lower entries and the lower limit in Theorem 4.1

The test keeps only rational vectors with the listed reduced-denominator
and coefficient bounds. We maximize directly on the kept points, which
does not change the support function of their convex hull.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ProofAtlas.FPP.Lattice

def coefficients (n : ℕ) : Set ℚ := {t | t.den ≤ n ∧ |(t : ℝ)| ≤ 1458}

theorem coefficients_finite (n : ℕ) : (coefficients n).Finite := by
  refine (((finite_Icc (-(1458 * (n : ℤ))) (1458 * n)).prod (finite_Iic n)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset ?_
  rintro q ⟨hd, hq⟩
  refine ⟨(q.num, q.den), ⟨abs_le.mp ?_, hd⟩, Rat.num_div_den _⟩
  have h : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
  have h' : |(q.num : ℝ)| ≤ 1458 * n := by
    rw [← h, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul hq (Nat.cast_le.mpr hd) (Nat.cast_nonneg _) (by norm_num)
  exact_mod_cast h'

/-- All and only the non-default successful tests of §3.1. -/
def kept (ν : normalizedLaws) (n : ℕ) : Set (ℚ × ℚ) :=
  {q | q.1.den ≤ n ∧ q.2.den ≤ n ∧ coeffNorm q ≤ 1458 ∧
    ∃ (j H ℓ : ℕ), 0 < j ∧ j ≤ n ∧ 0 < H ∧ 0 < ℓ ∧ H*ℓ ≤ n ∧
      4*coeffNorm q ≤ (1 / (j : ℝ))*H ∧
      field ν.val (crossing H ℓ (functional q) (1 / (j : ℝ))) <
        threshold H (coeffNorm q) (1 / (j : ℝ))}

theorem kept_finite (ν : normalizedLaws) (n : ℕ) : (kept ν n).Finite := by
  refine ((coefficients_finite n).prod (coefficients_finite n)).subset ?_
  rintro q ⟨ha, hb, hq, _⟩
  exact ⟨⟨ha, (le_add_of_nonneg_right (abs_nonneg _)).trans hq⟩,
    ⟨hb, (le_add_of_nonneg_left (abs_nonneg _)).trans hq⟩⟩

def lower (ν : normalizedLaws) (x : Direction) (n : ℕ) : ℝ :=
  sSup (insert 0 ((fun q => functional q x.val) '' kept ν n))

theorem lower_attained (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    lower ν x n ∈ insert 0 ((fun q => functional q x.val) '' kept ν n) :=
  (((kept_finite ν n).image _).insert _).isCompact.sSup_mem (insert_nonempty _ _)

theorem lower_nonneg (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    0 ≤ lower ν x n :=
  le_csSup (((kept_finite ν n).image _).insert _).bddAbove (mem_insert _ _)

theorem kept_le_lower {ν : normalizedLaws} (x : Direction) {n : ℕ} {q : ℚ × ℚ}
    (hq : q ∈ kept ν n) : functional q x.val ≤ lower ν x n :=
  le_csSup (((kept_finite ν n).image _).insert _).bddAbove
    (mem_insert_of_mem _ (mem_image_of_mem _ hq))

theorem lower_le_planeTime (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    lower ν x n ≤ planeTime ν x.val := by
  rcases lower_attained ν x n with h | ⟨q, hq, h⟩
  · rw [h]
    exact planeTime_nonneg _ _
  · obtain ⟨_, _, _, j, H, ℓ, hj, _, hH, hℓ, _, hsep, hrare⟩ := hq
    rw [← h]
    exact lower_certificate ν hH hℓ (coeffNorm_nonneg q) (functional_le q)
      (by positivity : 0 < 1 / (j : ℝ)) hsep hrare.le _

theorem lower_rational (ν : normalizedLaws) {n : ℕ} (hn : 0 < n) (p : Grid n) :
    ∃ r : ℚ, (r : ℝ) = lower ν (direction hn p) n := by
  rcases lower_attained ν (direction hn p) n with h | ⟨q, _, h⟩
  · exact ⟨0, by rw [h, Rat.cast_zero]⟩
  · refine ⟨q.1 * ((p.1.1.val : ℚ) / n) + q.2 * ((p.1.2.val : ℚ) / n), ?_⟩
    rw [← h]
    simp [functional_apply, direction]

/-- Lower half of (4.2) for arbitrary convergent nets of laws and directions. -/
theorem lower_eventually_gt {α : Type*} {l : Filter α}
    {ν : normalizedLaws} {x : Direction} {laws : α → normalizedLaws}
    {dirs : α → Direction} {levels : α → ℕ}
    (hν : Tendsto laws l (𝓝 ν)) (hx : Tendsto dirs l (𝓝 x)) (hn : Tendsto levels l atTop)
    {b : ℝ} (hb : b < planeTime ν x.val) :
    ∀ᶠ i in l, b < lower (laws i) (dirs i) (levels i) := by
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact Eventually.of_forall fun _ => hb0.trans_le (lower_nonneg _ _ _)
  obtain ⟨q, j, hj, hq, hqx, hslack⟩ := exists_strict_support ν x hb0 hb
  obtain ⟨H, ℓ, hH, hℓ, hsep, hrare⟩ := interior_certificate ν (coeffNorm_nonneg q)
    (functional_le q) (by positivity : 0 < 1 / (j : ℝ)) hslack
  have hu : Tendsto (fun i => (laws i).val) l (𝓝 ν.val) :=
    (continuous_subtype_val.tendsto ν).comp hν
  have hv : Tendsto (fun i => functional q (dirs i).val) l (𝓝 (functional q x.val)) :=
    ((functional q).continuous_of_finiteDimensional.tendsto _).comp
      ((continuous_subtype_val.tendsto x).comp hx)
  filter_upwards [hu.eventually hrare, hv.eventually (lt_mem_nhds hqx),
    hn.eventually (eventually_ge_atTop (q.1.den + q.2.den + j + H*ℓ))] with i hi hbi hni
  exact hbi.trans_le (kept_le_lower _ ⟨by omega, by omega, hq, j, H, ℓ, hj, by omega,
    hH, hℓ, by omega, hsep, hi⟩)

theorem lower_tendsto (ν : normalizedLaws) (x : Direction) :
    Tendsto (lower ν x) atTop (𝓝 (planeTime ν x.val)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ h => Eventually.of_forall fun n =>
    (lower_le_planeTime ν x n).trans_lt h⟩
  exact lower_eventually_gt tendsto_const_nhds tendsto_const_nhds tendsto_id hb

end ProofAtlas.FPP.Lattice
