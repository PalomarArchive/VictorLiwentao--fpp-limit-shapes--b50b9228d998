module

public import ProofAtlas.FPP.Upper
public import ProofAtlas.FPP.Lower
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Joint continuity and the uniform gap on all normalized laws

The family of test levels need not be nested. A hypothetical sequence
of large gaps supplies one sequence of levels, laws, and directions to
which both half-limit inequalities apply on a common subsequence.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ProofAtlas.FPP.Lattice

def profile (ν : normalizedLaws) (x : Direction) := planeTime ν x.val

theorem direction_compact : CompactSpace Direction := by
  apply (isCompact_iff_compactSpace (s := {x : Plane | ‖x‖ = 1})).mp
  simpa [Metric.sphere] using (isCompact_sphere (0 : Plane) 1)

/-- Both arguments vary jointly, including at degenerate laws. -/
theorem profile_continuous : Continuous (Function.uncurry profile) := by
  apply SeqContinuous.continuous
  intro s x hs
  have hν := (continuous_fst.tendsto _).comp hs
  have hx := (continuous_snd.tendsto _).comp hs
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [lower_eventually_gt hν hx tendsto_id hb] with i hi
    exact hi.trans_le (lower_le_planeTime _ _ _)
  · intro b hb
    filter_upwards [upper_eventually_lt hν hx tendsto_id hb] with i hi
    exact (planeTime_le_upper _ _ _).trans_lt hi

theorem gap_nonneg (ν : normalizedLaws) (x : Direction) (n : ℕ) :
    0 ≤ upper ν x n - lower ν x n :=
  sub_nonneg.mpr ((lower_le_planeTime _ _ _).trans (planeTime_le_upper _ _ _))

/-- Theorem 4.1 with all normalized laws and the full direction sphere. -/
theorem uniform_gap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ν : normalizedLaws) (x : Direction), upper ν x n - lower ν x n < ε := by
  let : CompactSpace Direction := direction_compact
  let : CompactSpace normalizedLaws := isCompact_iff_compactSpace.mp normalizedLaws_compact
  by_contra h
  rw [not_eventually] at h
  push Not at h
  obtain ⟨f, hf, hbad⟩ := subseq_forall_of_frequently (x := id)
    (p := fun n => ∃ (ν : normalizedLaws) (x : Direction), ε ≤ upper ν x n - lower ν x n)
    tendsto_id h
  change Tendsto f atTop atTop at hf
  choose laws dirs hfail using hbad
  obtain ⟨⟨ν,x⟩, _, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq
    (x := fun i => (laws i, dirs i)) (fun _ => mem_univ _)
  have hν : Tendsto (fun i => laws (φ i)) atTop (𝓝 ν) := (continuous_fst.tendsto _).comp ht
  have hx : Tendsto (fun i => dirs (φ i)) atTop (𝓝 x) := (continuous_snd.tendsto _).comp ht
  have hn := hf.comp hφ.tendsto_atTop
  obtain ⟨i, hlo, hhi⟩ := ((lower_eventually_gt hν hx hn
    (show planeTime ν x.val - ε/2 < planeTime ν x.val by linarith)).and
    (upper_eventually_lt hν hx hn
      (show planeTime ν x.val < planeTime ν x.val + ε/2 by linarith))).exists
  simp only [Function.comp_apply] at hlo hhi
  have hcontra : ε ≤ upper (laws (φ i)) (dirs (φ i)) (f (φ i)) -
      lower (laws (φ i)) (dirs (φ i)) (f (φ i)) := hfail _
  linarith

theorem lower_sub_le (ν : normalizedLaws) (x y : Direction) (n : ℕ) :
    lower ν x n - lower ν y n ≤ 1458 * dist x.val y.val := by
  rcases lower_attained ν x n with h | ⟨q, hq, h⟩
  · rw [h]
    exact (sub_nonpos.mpr (lower_nonneg _ _ _)).trans (by positivity)
  · rw [← h]
    refine (sub_le_sub_left (kept_le_lower y hq) _).trans ?_
    rw [← map_sub, dist_eq_norm]
    exact (functional_le _ _).trans (mul_le_mul_of_nonneg_right hq.2.2.1 (norm_nonneg _))

theorem upper_sub_le (ν : normalizedLaws) (x y : Direction) (n : ℕ) :
    upper ν x n - upper ν y n ≤ 1458 * dist x.val y.val := by
  rcases upper_attained ν y n with h | ⟨p, hp, h⟩
  · rw [h]
    exact (sub_nonpos.mpr (upper_le_default _ _ _)).trans (by positivity)
  · rw [← h]
    refine (sub_le_sub_right (upper_le_candidate hp) _).trans ?_
    unfold candidate graphBound
    linarith [dist_triangle x.val y.val (ray p.1)]

end ProofAtlas.FPP.Lattice
