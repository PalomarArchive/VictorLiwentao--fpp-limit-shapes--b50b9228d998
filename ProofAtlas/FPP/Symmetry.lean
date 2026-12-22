module

public import ProofAtlas.FPP.TimeConstant

/-! # Square symmetry of the passage-time seminorm -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

theorem meanTime_frame (ν : normalizedLaws) (z : Vertex) (swap neg : Bool) :
    meanTime ν (frame 0 swap neg z) ≤ meanTime ν z := by
  let f := frame 0 swap neg
  let m := field ν.val
  have h (w : Bond → ℝ≥0) : passageTime (f z) w ≤ passageTime z (w ∘ reindex f) := by
    apply le_csInf (costSet_nonempty _ _)
    rintro c ⟨b, ht⟩
    have hbox (p : Vertex) (hp : radius p ≤ b) : radius (f p) ≤ b :=
      (frame_radius _ _ _ _).trans (by simpa [radius] using hp)
    have htrip := trip_reindex (w := w) hbox (fun p q ↦ frame_taxicab 0 p q swap neg) ht
    rw [show f 0 = 0 from frame_zero ..] at htrip
    exact passageTime_le htrip
  have hp : MeasurePreserving (fun w : Bond → ℝ≥0 ↦ w ∘ reindex f) m m :=
    ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Bond ↦ ν.val.toMeasure) (reindex f).injective⟩
  apply ENNReal.toReal_mono (expected_ne_top _ _)
  unfold expected
  have hm := (passageTime_upperSemicontinuous z).measurable.coe_nnreal_ennreal
  refine le_trans ?_ (hp.lintegral_comp hm).le
  exact lintegral_mono (fun w ↦ ENNReal.coe_le_coe.mpr (h w))

theorem timeConstant_frame (ν : normalizedLaws) (z : Vertex) (swap neg : Bool) :
    timeConstant ν (frame 0 swap neg z) ≤ timeConstant ν z := by
  apply le_of_tendsto_of_tendsto' (tendsto_meanTime_div ν _) (tendsto_meanTime_div ν _)
  intro n
  have he : n • frame 0 swap neg z = frame 0 swap neg (n • z) := by
    cases swap <;> cases neg <;> ext <;> simp [frame]
  rw [he]
  exact div_le_div_of_nonneg_right (meanTime_frame ..) (Nat.cast_nonneg _)

def planeFrame (swap neg : Bool) (x : Plane) : Plane :=
  let t := if neg then -x.1 else x.1
  if swap then (x.2, t) else (t, x.2)

theorem planeTime_frame (ν : normalizedLaws) (v : Plane) (swap neg : Bool) :
    planeTime ν (planeFrame swap neg v) ≤ planeTime ν v := by
  have hf : Continuous (planeFrame swap neg) := by
    unfold planeFrame
    cases swap <;> cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hc := planeTime_continuous ν
  apply le_of_tendsto_of_tendsto'
    ((hc.comp hf).continuousAt.tendsto.comp (tendsto_location v))
    (hc.continuousAt.tendsto.comp (tendsto_location v))
  intro n
  let s := approximation v n
  have he : planeFrame swap neg (location s) = location (frame 0 swap neg s.1, s.2) := by
    cases swap <;> cases neg <;> ext <;> simp [frame, planeFrame, location, point]
  change planeTime ν (planeFrame swap neg (location s)) ≤ planeTime ν (location s)
  rw [he, planeTime_location, planeTime_location]
  exact div_le_div_of_nonneg_right (timeConstant_frame ..) (Nat.cast_nonneg _)

theorem planeTime_swap (ν : normalizedLaws) (v : Plane) :
    planeTime ν (v.2, v.1) = planeTime ν v :=
  le_antisymm (planeTime_frame ν v true false) (planeTime_frame ν (v.2,v.1) true false)

theorem planeTime_reflect (ν : normalizedLaws) (v : Plane) :
    planeTime ν (-v.1, v.2) = planeTime ν v := by
  refine le_antisymm (planeTime_frame ν v false true) ?_
  simpa [planeFrame] using planeTime_frame ν (-v.1,v.2) false true

theorem planeTime_axis (ν : normalizedLaws) (a : ℝ) :
    planeTime ν (a, 0) = |a| * timeConstant ν east := by
  rw [← planeTime_point, ← planeTime_smul]
  simp [point, east]

/-- Reflecting across an axis and using the triangle inequality shows that
projection onto either coordinate axis cannot increase the time constant. -/
theorem planeTime_lower (ν : normalizedLaws) (v : Plane) :
    timeConstant ν east * ‖v‖ ≤ planeTime ν v := by
  have h (p : Plane) : timeConstant ν east * |p.1| ≤ planeTime ν p := by
    have ha := planeTime_add_le ν p (-(-p.1,p.2))
    have he : p + -(-p.1,p.2) = (2*p.1,0) := by ext <;> simp [two_mul]
    rw [he, planeTime_neg, planeTime_reflect, planeTime_axis, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
    linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |v.2| |v.1| with hle | hle
  · rw [max_eq_left hle]
    exact h v
  · rw [max_eq_right hle, ← planeTime_swap ν v]
    exact h (v.2,v.1)

theorem planeTime_vanish (ν : normalizedLaws) (h : timeConstant ν east = 0) (v : Plane) :
    planeTime ν v = 0 := by
  refine le_antisymm ?_ (planeTime_nonneg _ _)
  have ha := planeTime_add_le ν (v.1, 0) (0, v.2)
  rw [show ((v.1, 0) : Plane) + (0, v.2) = v by simp, ← planeTime_swap ν (0,v.2)] at ha
  simpa [planeTime_axis, h] using ha

theorem planeTime_dichotomy (ν : normalizedLaws) :
    (∀ v, planeTime ν v = 0) ∨ (∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ planeTime ν v) := by
  rcases (timeConstant_nonneg ν east).eq_or_lt with h | h
  · exact Or.inl (planeTime_vanish ν h.symm)
  · exact Or.inr ⟨_, h, planeTime_lower ν⟩

end ProofAtlas.FPP.Lattice
