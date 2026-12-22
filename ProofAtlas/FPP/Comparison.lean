module

public import ProofAtlas.FPP.LawNorm

/-!
# Concavity of passage times for coupled edge laws

Tensor a common one-edge probability space once. On a full-probability
event the edge inequality and all ray limits hold simultaneously. This
allows arbitrary dependence at a single edge, and needs no single-edge
moment beyond the assumptions defining admissibility.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice

theorem Trip.weighted {a b : ℝ≥0} {u v w : Environment} {B : ℕ} {x y : Vertex} {t : ℝ≥0}
    (h : Trip B w x y t) (hw : ∀ e, a*u e + b*v e ≤ w e) :
    ∃ r s, Trip B u x y r ∧ Trip B v x y s ∧ a*r + b*s ≤ t := by
  induction h with
  | stay hx => exact ⟨_,_,.stay hx,.stay hx,by simp⟩
  | step hx hy hxy => exact ⟨_,_,.step hx hy hxy,.step hx hy hxy,hw _⟩
  | append _ _ ih ij =>
    obtain ⟨r,s,hr,hs,h₁⟩ := ih
    obtain ⟨p,q,hp,hq,h₂⟩ := ij
    refine ⟨_,_,hr.append hp,hs.append hq,?_⟩
    rw [mul_add, mul_add, add_add_add_comm]
    exact add_le_add h₁ h₂

theorem travel_weighted {a b : ℝ≥0} {u v w : Environment}
    (hw : ∀ e, a*u e + b*v e ≤ w e) (z : Vertex) :
    (a : ℝ) * travel z u + (b : ℝ) * travel z v ≤ travel z w := by
  have h : a * passageTime z u + b * passageTime z v ≤ passageTime z w := by
    refine le_csInf (costSet_nonempty _ _) ?_
    rintro t ⟨B,ht⟩
    obtain ⟨r,s,hr,hs,hc⟩ := ht.weighted hw
    exact (add_le_add (mul_le_mul_right (passageTime_le hr) a)
      (mul_le_mul_right (passageTime_le hs) b)).trans hc
  exact NNReal.coe_le_coe.mpr h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν ρ σ : AdmissibleLaw} {X Y Z : Ω → ℝ≥0}

theorem ae_coupled_rays (hX : Measurable X) (hlX : HasLaw X ν.val P) :
    ∀ᵐ w ∂draws P, ∀ z : Vertex,
      Tendsto (fun n : ℕ => travel (n • z) (X ∘ w) / n) atTop (𝓝 (lawTime ν (point z))) := by
  have hm : MeasurePreserving (fun w : Bond → Ω => X ∘ w) (draws P) (field ν.val) :=
    ⟨measurable_pi_iff.mpr fun _ => hX.comp (measurable_pi_apply _), (field_law hX hlX).map_eq⟩
  exact hm.quasiMeasurePreserving.ae (normalized_limit.ae_lawTime_ray ν)

/-- Joint monotonicity, rescaling and concavity under a single coupling. -/
theorem lawTime_weighted {a b : ℝ≥0} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P) (hlZ : HasLaw Z σ.val P)
    (hm : ∀ᵐ ω ∂P, a * X ω + b * Y ω ≤ Z ω) (u : Plane) :
    (a : ℝ) * lawTime ν u + (b : ℝ) * lawTime ρ u ≤ lawTime σ u := by
  have hW : ∀ᵐ w ∂draws P, ∀ e : Bond, a * X (w e) + b * Y (w e) ≤ Z (w e) :=
    ae_all_iff.mpr fun e => (measurePreserving_eval_infinitePi (fun _ : Bond => P) e
      ).quasiMeasurePreserving.ae hm
  obtain ⟨w, hw, hu, hv, hz⟩ := (hW.and ((ae_coupled_rays hX hlX).and
    ((ae_coupled_rays hY hlY).and (ae_coupled_rays hZ hlZ)))).exists
  have hint (z : Vertex) : (a : ℝ) * lawTime ν (point z) + (b : ℝ) * lawTime ρ (point z)
      ≤ lawTime σ (point z) := by
    refine le_of_tendsto_of_tendsto' (((hu z).const_mul _).add ((hv z).const_mul _)) (hz z)
      fun n => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (travel_weighted (u := X ∘ w) (v := Y ∘ w)
      (w := Z ∘ w) hw _) (Nat.cast_nonneg _)
  have hlim (τ : AdmissibleLaw) := ((lawTime_continuous τ).tendsto _).comp (tendsto_location u)
  refine le_of_tendsto_of_tendsto' (((hlim ν).const_mul _).add ((hlim ρ).const_mul _))
    (hlim σ) fun n => ?_
  let s := approximation u n
  have hh := mul_le_mul_of_nonneg_left (hint s.1) (abs_nonneg ((s.2.val : ℝ)⁻¹))
  simpa only [Function.comp_apply, location, lawTime_smul, mul_add, mul_left_comm, s] using hh

theorem lawTime_compare {a : ℝ≥0} (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hm : ∀ᵐ ω ∂P, a * X ω ≤ Y ω) (u : Plane) :
    (a : ℝ) * lawTime ν u ≤ lawTime ρ u := by
  simpa using lawTime_weighted (a := a) (b := 0) hX hX hY hlX hlX hlY (by simpa using hm) u

theorem lawTime_mono (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hm : X ≤ᵐ[P] Y) (u : Plane) : lawTime ν u ≤ lawTime ρ u := by
  simpa using lawTime_compare (a := 1) hX hY hlX hlY (by simpa using (show ∀ᵐ ω ∂P, X ω ≤ Y ω from hm)) u

end ProofAtlas.FPP.Lattice
