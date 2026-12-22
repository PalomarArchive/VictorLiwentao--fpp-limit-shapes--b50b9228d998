module

public import ProofAtlas.FPP.Symmetry
public import ProofAtlas.FPP.Directions
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Strictly interior rational supporting functionals for planar passage times
-/

@[expose] public section

noncomputable section
namespace ProofAtlas.FPP.Lattice

def coeffNorm (q : ℚ × ℚ) : ℝ := |(q.1 : ℝ)| + |(q.2 : ℝ)|

def functional (q : ℚ × ℚ) : Plane →ₗ[ℝ] ℝ :=
  (q.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (q.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ

theorem functional_apply (q : ℚ × ℚ) (v : Plane) :
    functional q v = (q.1 : ℝ) * v.1 + (q.2 : ℝ) * v.2 := rfl

theorem coeffNorm_nonneg (q : ℚ × ℚ) : 0 ≤ coeffNorm q :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem functional_abs_le (q : ℚ × ℚ) (v : Plane) :
    |functional q v| ≤ coeffNorm q * ‖v‖ := by
  rw [functional_apply, coeffNorm, add_mul, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

theorem functional_le (q : ℚ × ℚ) (v : Plane) : functional q v ≤ coeffNorm q * ‖v‖ :=
  (le_abs_self _).trans (functional_abs_le q v)

theorem coeffNorm_le {q : ℚ × ℚ} {C : ℝ} (h : ∀ u, functional q u ≤ C * ‖u‖) :
    coeffNorm q ≤ C := by
  let s (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1
  have hs (a : ℝ) : a * s a = |a| := by
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have hn (a : ℝ) : |s a| = 1 := by unfold s; split <;> simp
  simpa only [coeffNorm, functional_apply, hs, Prod.norm_def, Real.norm_eq_abs, hn, max_self, mul_one]
    using h (s q.1, s q.2)

/-- Extend the exact supporting form on the line through a unit vector. -/
theorem planeTime_support (ν : normalizedLaws) (x : Direction) :
    ∃ f : Plane →ₗ[ℝ] ℝ, f x.val = planeTime ν x.val ∧ ∀ u, f u ≤ planeTime ν u := by
  obtain ⟨d, _, hd⟩ := exists_dual_vector'' ℝ x.val
  simp [x.property] at hd
  let S := Submodule.span ℝ {x.val}
  let f : S →ₗ[ℝ] ℝ := planeTime ν x.val • d.toLinearMap.comp S.subtype
  have he (u : S) : f u = planeTime ν x.val * d u.val := rfl
  have hle (u : S) : f u ≤ timeSeminorm ν u.val := by
    rw [he]
    change _ ≤ planeTime ν u.val
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
    rw [← ha, map_smul, hd, smul_eq_mul, mul_one, mul_comm, planeTime_smul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (planeTime_nonneg _ _)
  obtain ⟨g, hg, hdom⟩ := Module.Dual.exists_extension_of_le_seminorm_real S f hle
  let u : S := ⟨x.val, Submodule.subset_span (Set.mem_singleton _)⟩
  refine ⟨g, ?_, fun y => (le_abs_self _).trans (hdom y)⟩
  change g u.val = _
  rw [hg, he, show u.val = x.val from rfl, hd, mul_one]

private theorem approximate_form (f : Plane →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ∀ u : Plane, |functional q u - f u| ≤ 2 * ε * ‖u‖ := by
  have approximate (x : ℝ) : ∃ a : ℚ, |(a : ℝ) - x| ≤ ε := by
    obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
    exact ⟨a, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha⟩ := approximate (f (1, 0))
  obtain ⟨b, hb⟩ := approximate (f (0, 1))
  refine ⟨(a,b), fun u => ?_⟩
  have hf : f u = u.1 * f (1,0) + u.2 * f (0,1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [functional_apply, hf]
  change |a * u.1 + b * u.2 - _| ≤ _
  rw [show (a : ℝ) * u.1 + b * u.2 - (u.1 * f (1,0) + u.2 * f (0,1)) =
    (a - f (1,0)) * u.1 + (b - f (0,1)) * u.2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul ha (le_max_left _ _) (abs_nonneg _) hε.le)
    (mul_le_mul hb (le_max_right _ _) (abs_nonneg _) hε.le)

/-- Every nonnegative target below the time constant is exceeded by
an interior rational form with slack of the listed reciprocal-integer type. -/
theorem exists_strict_support (ν : normalizedLaws) (x : Direction) {b : ℝ}
    (hb : 0 ≤ b) (hlt : b < planeTime ν x.val) :
    ∃ (q : ℚ × ℚ) (j : ℕ), 0 < j ∧ coeffNorm q ≤ 1458 ∧ b < functional q x.val ∧
      ∀ u, functional q u + 4 * (1 / (j : ℝ)) * ‖u‖ ≤ planeTime ν u := by
  have hp := hb.trans_lt hlt
  obtain ⟨c, hc, hmin⟩ := (planeTime_dichotomy ν).resolve_left fun h => hp.ne' (h _)
  obtain ⟨f, hfx, hfu⟩ := planeTime_support ν x
  obtain ⟨t, ht, ht'⟩ := exists_between ((div_lt_one hp).mpr hlt)
  have ht0 : 0 < t := (div_nonneg hb hp.le).trans_lt ht
  have htp := (div_lt_iff₀ hp).mp ht
  have htc : 0 < (1 - t) * c := mul_pos (sub_pos.mpr ht') hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < min ((1-t)*c/6)
    ((t * planeTime ν x.val - b)/2) by exact lt_min (by linarith) (by linarith))
  let ε : ℝ := 1 / ((k+1 : ℕ) : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  rw [← Nat.cast_succ] at hk
  have hc' : 6 * ε ≤ (1-t)*c := by linarith [(lt_min_iff.mp hk).1]
  have hb' : b < t * planeTime ν x.val - 2*ε := by linarith [(lt_min_iff.mp hk).2]
  obtain ⟨q, hq⟩ := approximate_form (t • f) he
  simp only [LinearMap.smul_apply, smul_eq_mul] at hq
  have hslack (u : Plane) : functional q u + 4 * ε * ‖u‖ ≤ planeTime ν u := by
    have hbnd := (abs_le.mp (hq u)).2
    have h1 := mul_le_mul_of_nonneg_left (hfu u) ht0.le
    have h2 := mul_le_mul_of_nonneg_left (hmin u) (sub_nonneg.mpr ht'.le)
    have h3 := mul_le_mul_of_nonneg_right hc' (norm_nonneg u)
    linarith
  refine ⟨q, k+1, Nat.succ_pos _, coeffNorm_le fun u => ?_, ?_, hslack⟩
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * ε * ‖u‖)).trans
      ((hslack u).trans (planeTime_le_norm ν u))
  · have hx := (abs_le.mp (hq x.val)).1
    rw [hfx, x.property, mul_one] at hx
    linarith

end ProofAtlas.FPP.Lattice
