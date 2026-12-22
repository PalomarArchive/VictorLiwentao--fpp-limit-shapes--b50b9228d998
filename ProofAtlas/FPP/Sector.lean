module

public import ProofAtlas.FPP.AtomData

/-! # Reducing any square-boundary direction to the fundamental sector -/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open Set

/-- The smaller absolute coordinate on the unit square. -/
def shortCoord (v : Direction) : ℝ := min |v.val.1| |v.val.2|

theorem shortCoord_nonneg (v : Direction) : 0 ≤ shortCoord v :=
  le_min (abs_nonneg _) (abs_nonneg _)

theorem longCoord_one (v : Direction) : max |v.val.1| |v.val.2| = 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using v.property

theorem shortCoord_le_one (v : Direction) : shortCoord v ≤ 1 :=
  ((min_le_left _ _).trans (le_max_left _ _)).trans_eq (longCoord_one v)

/-- Parameter of the representative under coordinate permutations, sign
changes and positive scaling. -/
def sector (v : Direction) : ℝ := (1 - shortCoord v) / (1 + shortCoord v)

theorem sector_mem (v : Direction) : sector v ∈ Icc (0:ℝ) 1 := by
  have h := shortCoord_nonneg v
  exact ⟨div_nonneg (sub_nonneg.mpr (shortCoord_le_one v)) (by positivity),
    div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem sector_point (v : Direction) :
    (1 + shortCoord v) • diamondPoint (sector v) = ((1,shortCoord v) : Plane) := by
  have h : 0 < 1 + shortCoord v := by linarith [shortCoord_nonneg v]
  ext <;> simp only [diamondPoint,sector,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> ring

private theorem planeTime_abs_fst (ν : normalizedLaws) (x y : ℝ) :
    planeTime ν (|x|,y) = planeTime ν (x,y) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx]
  exact planeTime_reflect ν (x,y)

private theorem planeTime_abs (ν : normalizedLaws) (x y : ℝ) :
    planeTime ν (|x|,|y|) = planeTime ν (x,y) := by
  rw [planeTime_abs_fst,← planeTime_swap ν (x,|y|),← planeTime_swap ν (x,y)]
  exact planeTime_abs_fst _ _ _

theorem sector_lawTime (ν : AdmissibleLaw) (v : Direction) :
    lawTime ν v.val = (1 + shortCoord v) * lawTime ν (diamondPoint (sector v)) := by
  have hp : 0 < 1 + shortCoord v := by linarith [shortCoord_nonneg v]
  have he := lawTime_smul ν (diamondPoint (sector v)) (1 + shortCoord v)
  rw [sector_point,abs_of_pos hp] at he
  rw [← he,lawTime,lawTime,← planeTime_abs (unitLaw ν) v.val.1 v.val.2]
  congr 1
  have hmax := longCoord_one v
  unfold shortCoord
  rcases le_total |v.val.1| |v.val.2| with h|h
  · rw [max_eq_right h] at hmax
    rw [min_eq_left h,hmax]
    exact (planeTime_swap _ _).symm
  rw [max_eq_left h] at hmax
  rw [min_eq_right h,hmax]

theorem sector_radius (ν : AdmissibleLaw) (v : Direction) :
    ProofAtlas.FPP.radius (limitShape ν) v =
      ((1 + shortCoord v) * lawTime ν (diamondPoint (sector v)))⁻¹ := by
  rw [ProofAtlas.FPP.radius,(radius_isGreatest (limitShape_compact ν) (limitShape_convex ν)
    (zero_interior_limitShape ν) v).csSup_eq,gauge_limitShape,sector_lawTime]

theorem sector_radius_eq {μ ν : AdmissibleLaw} {v : Direction}
    (he : lawTime μ (diamondPoint (sector v)) = lawTime ν (diamondPoint (sector v))) :
    ProofAtlas.FPP.radius (limitShape μ) v = ProofAtlas.FPP.radius (limitShape ν) v := by
  rw [sector_radius,sector_radius,he]

end ProofAtlas.FPP.Lattice
