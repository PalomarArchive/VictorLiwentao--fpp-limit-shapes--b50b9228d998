module

public import ProofAtlas.FPP.RayRadius
public import ProofAtlas.FPP.BoxSearch

/-!
# Positive boxes for radii and their rational computation
Invert the computed intervals, exchanging their two endpoints. The
minimum endpoint of every gauge interval is positive because it is itself
attained by an admissible law.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory
open scoped NNReal ENNReal

variable {d k : ℕ}

def RealizedRadii (k : ℕ) (S : Fin d → ℝ) (ε : ℝ≥0) (a b : Fin d → ℝ) : Prop :=
  (∀ i, 0 < a i ∧ a i < b i) ∧ ∀ y ∈ Icc a b,
    (∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧
      (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+ε)) ∧ ∀ i, rayRadius ν (S i) = y i) ∧
    (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) ∧ ∀ i, rayRadius ν (S i) = y i)

theorem inverse_box {S : Fin d → ℝ} {ε : ℝ≥0} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (h : ∀ y ∈ Icc a b,
      (∃ ν : AdmissibleLaw, FewAtoms ν.val k ∧
        (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+ε)) ∧
        ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i) ∧
      (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) ∧
        ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i)) :
    RealizedRadii k S ε b⁻¹ a⁻¹ := by
  obtain ⟨ν,_,_,hν⟩ := (h a ⟨le_rfl,fun i => (hab i).le⟩).1
  have hp (i) : 0 < a i := (gauge_diamond_pos ν (S i)).trans_eq (hν i)
  have hq (i) := (hp i).trans (hab i)
  refine ⟨fun i => ⟨inv_pos.mpr (hq i), inv_lt_inv₀ (hq i) (hp i) |>.mpr (hab i)⟩,
    fun y hy => ?_⟩
  have hpos (i) : 0 < y i := (inv_pos.mpr (hq i)).trans_le (hy.1 i)
  have hA : a ≤ y⁻¹ := by
    intro i
    simpa using (inv_le_inv₀ (inv_pos.mpr (hp i)) (hpos i)).mpr (hy.2 i)
  have hB : y⁻¹ ≤ b := by
    intro i
    simpa using (inv_le_inv₀ (hpos i) (inv_pos.mpr (hq i))).mpr (hy.1 i)
  obtain ⟨⟨μ,hf,hb,hμ⟩,ρ,hs,hρ⟩ := h y⁻¹ ⟨hA,hB⟩
  refine ⟨⟨μ,hf,hb,fun i => ?_⟩,ρ,hs,fun i => ?_⟩
  · rw [rayRadius_eq,hμ,Pi.inv_apply,inv_inv]
  · rw [rayRadius_eq,hρ,Pi.inv_apply,inv_inv]

theorem radii_box {S : Fin d → ℝ} (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) (hd : d ≤ 2*k-1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, RealizedRadii k S ε a b := by
  obtain ⟨_,_,hab,h⟩ := radial_box hk hs hi hd hε
  exact ⟨_,_,inverse_box hab h⟩

def rationalRadiiBox (k : ℕ) (S : Fin d → ℚ) (ε : ℚ)
    (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) : BoxSearch.Output d :=
  let V := rationalBox k S ε hk hs hi hd hε
  fun i => ((V i).2⁻¹,(V i).1⁻¹)

theorem rationalRadiiBox_spec {S : Fin d → ℚ} {ε : ℚ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    let V := rationalRadiiBox k S ε hk hs hi hd hε
    RealizedRadii k (fun i => S i) (ε:ℝ).toNNReal
      (fun i => ((V i).1:ℝ)) (fun i => ((V i).2:ℝ)) := by
  let U := rationalBox k S ε hk hs hi hd hε
  let a : Fin d → ℝ := fun i => (U i).1
  let b : Fin d → ℝ := fun i => (U i).2
  obtain ⟨hu,hm⟩ := rationalBox_spec hk hs hi hd hε
  have hab : ∀ i, a i < b i := fun i => Rat.cast_lt.mpr (hu i)
  have hr := inverse_box (k:=k) (S:=fun i => (S i:ℝ)) (ε:=(ε:ℝ).toNNReal) hab
    (fun y hy => hm y (fun i => ⟨hy.1 i,hy.2 i⟩))
  simp only [rationalRadiiBox,Rat.cast_inv]
  exact hr

end ProofAtlas.FPP.Lattice
