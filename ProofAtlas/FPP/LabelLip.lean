module

public import ProofAtlas.FPP.Resampling
public import ProofAtlas.FPP.UpperRat
public import ProofAtlas.FPP.Kesten
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Almost optimal paths under independent resampling

For each first configuration the perturbation estimate holds for every
simple candidate. Use the length estimate and take the infimum before
integrating over that configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Resample

variable {k : ℕ} {M b : ℝ} {a ρ : ℝ≥0} {ν ν' : AdmissibleLaw} {u v : LabelData k}

def LengthControl (C : ℝ) (R : Environment → ℝ) (w : Environment) :=
  ∀ (V : Finset Vertex) (z : Vertex) (p : List Bond), p ∈ paths V 0 z →
    (p.length : ℝ) ≤ C * ((p.map w).sum : ℝ) + R w

variable {C : ℝ} {R : Environment → ℝ}

theorem expected_travel (hM : 0 < M) (hb : 0 < b) (hC : 0 < C)
    (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (z : Vertex) (l : Configuration k) (hR : LengthControl C R (original u l))
    (hi : Integrable (fun r ↦ travel z (updated v l r)) (draws (noise hb hu hv).toMeasure)) :
    (∫ r, travel z (updated v l r) ∂draws (noise hb hu hv).toMeasure) ≤
      (1 + extra M b u v * C) * travel z (original u l) + extra M b u v * R (original u l) := by
  have he := extra_nonneg hM hb u v
  have hp : 0 < 1 + extra M b u v * C := by positivity
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hp, travel, passageTime,
    ← Real.toNNReal_le_iff_le_coe]
  apply le_csInf (costSet_nonempty z _)
  rintro t ⟨B,h⟩
  obtain ⟨l',hl',ht⟩ := Rounding.trip_to_route h
  obtain ⟨p,hp',hcost⟩ := paths_dominates hl' (original u l)
  have hlen := hR _ _ _ hp'
  have hc : ((p.map (original u l)).sum : ℝ) ≤ t :=
    NNReal.coe_le_coe.mpr (hcost.trans_eq ht)
  rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀' hp, sub_le_iff_le_add]
  refine le_trans (integral_mono hi (cost_integrable v l p _) (fun r ↦
    NNReal.coe_le_coe.mpr (passageTime_le (Rounding.route_to_trip (paths_route hp') _)))) ?_
  refine le_trans (expected_path hM hb hu hv l p) ?_
  have hlen' := hlen.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc hC.le) _)
  linarith only [hc, mul_le_mul_of_nonneg_left hlen' he]

theorem mean_compare (hM : 0 < M) (hb : 0 < b) (hC : 0 < C)
    (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (hi : Integrable R (field ν.val)) (hE : (∫ w, R w ∂field ν.val) ≤ C)
    (hR : ∀ᵐ w ∂field ν.val, LengthControl C R w) (z : Vertex) :
    (rawMean ν'.val z).toReal ≤
      (1 + extra M b u v * C) * (rawMean ν.val z).toReal + extra M b u v * C := by
  have hu' := original_law hu.1
  have hv' := updated_law hb hu hv
  have hJ := hv'.integrable_comp (travel_integrable_admissible ν' z)
  have hI := hu'.integrable_comp (travel_integrable_admissible ν z)
  have hd := hu'.integrable_comp hi
  have hm : MeasurePreserving (original u) (draws (labels hu.1).toMeasure) (field ν.val) :=
    ⟨measurable_pi_iff.mpr (fun _ ↦ (measurable_of_countable (observe u)).comp
      (measurable_pi_apply _)),hu'.map_eq⟩
  rw [← travel_integral_admissible, ← hv'.integral_comp
    (travel_integrable_admissible ν' z).aestronglyMeasurable, integral_prod _ hJ]
  refine le_trans (integral_mono_ae hJ.integral_prod_left
    (((hI.const_mul (1 + extra M b u v * C))).add (hd.const_mul (extra M b u v))) ?_) ?_
  · filter_upwards [hJ.prod_right_ae, hm.quasiMeasurePreserving.ae hR] with l hl hl'
    exact expected_travel hM hb hC hu hv z l hl' hl
  simp only [Pi.add_apply]
  rw [integral_add (hI.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul,
    hu'.integral_comp (travel_integrable_admissible ν z).aestronglyMeasurable,
    hu'.integral_comp hi.aestronglyMeasurable, travel_integral_admissible]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (extra_nonneg hM hb _ _))

theorem law_compare (hM : 0 < M) (hb : 0 < b) (hC : 0 < C)
    (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v)
    (hi : Integrable R (field ν.val)) (hE : (∫ w, R w ∂field ν.val) ≤ C)
    (hR : ∀ᵐ w ∂field ν.val, LengthControl C R w) (x : Plane) :
    lawTime ν' x ≤ (1 + extra M b u v * C) * lawTime ν x := by
  let d := extra M b u v * C
  have hz (z : Vertex) : lawTime ν' (point z) ≤ (1+d) * lawTime ν (point z) := by
    have ht := ((tendsto_lawTime ν z).const_mul (1+d)).add
      ((tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto' (tendsto_lawTime ν' z) ht
    intro n
    simp only [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (mean_compare hM hb hC hu hv hi hE hR _) (Nat.cast_nonneg _)
  apply le_of_tendsto_of_tendsto' (((lawTime_continuous ν').tendsto _).comp (tendsto_location x))
    ((((lawTime_continuous ν).tendsto _).comp (tendsto_location x)).const_mul (1+d))
  intro j
  simp only [Function.comp_apply, location, lawTime_smul]
  rw [mul_left_comm (1+d)]
  exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)

/-- The direct eastward edge bounds the mean cost along the east axis. -/
theorem law_east_le (hM : 0 < M) (hu : LabelPatch M b a ρ ν u) :
    lawTime ν (point east) ≤ M := by
  refine (lawTime_le_integral ν _).trans ?_
  have hm := original_law hu.1
  have hi := travel_integrable_admissible ν east
  rw [← hm.integral_comp hi.aestronglyMeasurable]
  have h (l : Configuration k) : travel east (original u l) ≤ M := by
    have ht : Trip 1 (original u l) 0 east (original u l s(0,east)) :=
      Trip.step (by decide) (by decide) (by decide)
    exact (NNReal.coe_le_coe.mpr (passageTime_le ht)).trans (observe_le hM hu _)
  simpa using integral_mono (hm.integrable_comp hi) (integrable_const M) h

theorem law_upper (hM : 0 < M) (hu : LabelPatch M b a ρ ν u) (x : Plane) :
    lawTime ν x ≤ 2*M*‖x‖ := by
  have hs (t : ℝ) : lawTime ν (t,0) = |t| * lawTime ν (point east) := by
    rw [← lawTime_smul]
    simp [point,east]
  have hsym (t : ℝ) : lawTime ν (0,t) = lawTime ν (t,0) := by
    rw [lawTime,lawTime,← planeTime_swap _ (0,t)]
  have h := lawTime_add_le ν (x.1,0) (0,x.2)
  rw [show (x.1,0) + ((0,x.2) : Plane) = x by simp, hsym,hs,hs] at h
  have hl : |x.1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le x)
  have hr : |x.2| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_snd_le x)
  have hloc (t : ℝ) (ht : |t| ≤ ‖x‖) : |t| * lawTime ν (point east) ≤ ‖x‖ * M :=
    mul_le_mul ht (law_east_le hM hu) (lawTime_nonneg _ _) (norm_nonneg _)
  exact h.trans (by linarith only [hloc _ hl,hloc _ hr])

end Resample

/-- Lemma 6.1 on all labelled patches. The same constant works
simultaneously for all atom counts. -/
theorem labelled_lipschitz {M b : ℝ} {a ρ : ℝ≥0} (hM : 0 < M) (hb : 0 < b)
    (ha : 0 < a) (hρ : ρ < bondThreshold) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (ν ν' : AdmissibleLaw) (u v : LabelData k),
      LabelPatch M b a ρ ν u → LabelPatch M b a ρ ν' v → ∀ x : Plane,
      |lawTime ν x - lawTime ν' x| ≤ C * dist u v * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := kesten hρ ha
  let D := (1+M/b) * C * (2*M)
  have hD : 0 < D := by unfold D; positivity
  have hdir {k : ℕ} (ν ν' : AdmissibleLaw) (u v : LabelData k)
      (hu : LabelPatch M b a ρ ν u) (hv : LabelPatch M b a ρ ν' v) (x : Plane) :
      lawTime ν' x - lawTime ν x ≤ D * dist u v * ‖x‖ := by
    obtain ⟨R,hi,hE,_,hR⟩ := h ν.val hu.2.2.2
    have he := Resample.law_compare hM hb hC hu hv hi hE hR x
    have hp := mul_nonneg (Resample.extra_nonneg hM hb u v) hC.le
    calc
      _ ≤ Resample.extra M b u v * C * lawTime ν x := by linarith only [he]
      _ ≤ Resample.extra M b u v * C * (2*M*‖x‖) :=
        mul_le_mul_of_nonneg_left (Resample.law_upper hM hu _) hp
      _ = _ := by unfold D Resample.extra; ring
  refine ⟨D,hD,fun ν ν' u v hu hv x ↦ abs_sub_le_iff.mpr ⟨?_,hdir ν ν' u v hu hv x⟩⟩
  rw [dist_comm]
  exact hdir ν' ν v u hv hu x

end ProofAtlas.FPP.Lattice
