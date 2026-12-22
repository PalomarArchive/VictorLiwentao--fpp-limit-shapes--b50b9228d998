module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-!
# The prefix-independent response of a concave perturbation

This is the analytic step in Lemma 7.1. For an arbitrary jointly concave
response with the stated baseline and bounds, the limit is the supremum
of all positive-height ratios over *all* positive prefixes. Convergence
is uniform even on an unbounded rectangle with positive lower corner.
-/

@[expose] public section

open Set Filter Topology
namespace ProofAtlas.FPP.Interpolation

variable {ι : Type} [Finite ι]

def domain (ι : Type) : Set ((ι → ℝ) × ℝ) := {p | (∀ i, 0 < p.1 i) ∧ 0 ≤ p.2}

theorem uniform_response {F : ((ι → ℝ) × ℝ) → ℝ}
    (hc : ConcaveOn ℝ (domain ι) F)
    (h0 : ∀ a : ι → ℝ, (∀ i, 0 < a i) → F (a,0) = 0)
    (hpos : ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∀ t : ℝ, 0 < t → 0 < F (a,t) ∧ F (a,t) ≤ t) :
    ∃ D ∈ Ioc (0 : ℝ) 1, ∀ A : ι → ℝ, (∀ i, 0 < A i) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : ι → ℝ, A ≤ a →
        |F (a,t) / t - D| < ε := by
  let S := {r : ℝ | ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ ∃ t : ℝ, 0 < t ∧ r = F (a,t) / t}
  have hmem : F (1,1) / 1 ∈ S := ⟨1, fun _ => zero_lt_one, 1, zero_lt_one, rfl⟩
  have hS : S.Nonempty := ⟨_, hmem⟩
  have hub : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨a,ha,t,ht,rfl⟩
    exact (div_le_one ht).mpr (hpos a ha t ht).2
  have hb : BddAbove S := ⟨1, hub⟩
  have hD : 0 < sSup S := (div_pos (hpos 1 (fun _ => zero_lt_one) 1 zero_lt_one).1
    zero_lt_one).trans_le (le_csSup hb hmem)
  refine ⟨sSup S, ⟨hD,csSup_le hS hub⟩, fun A hA ε hε => ?_⟩
  obtain ⟨r,⟨a',ha',s,hs,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hε)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t / s * a' i < A i := by
    apply eventually_all.mpr
    intro i
    exact (((continuous_id.div_const s).mul continuous_const).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hA i : (0 : ℝ) / s * a' i < A i))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hs : ∀ᶠ t in 𝓝 (0 : ℝ), t < s).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hsmall' hts ht a ha
  change 0 < t at ht
  let θ := t / s
  have hθ : 0 < θ := div_pos ht hs
  have hθ' : 0 < 1-θ := sub_pos.mpr ((div_lt_one hs).mpr hts)
  let b : ι → ℝ := fun i => (a i - θ*a' i)/(1-θ)
  have hb' (i : ι) : 0 < b i := div_pos (sub_pos.mpr ((hsmall' i).trans_le (ha i))) hθ'
  have he : θ • (a',s) + (1-θ) • (b, (0 : ℝ)) = (a,t) := by
    ext i
    · change θ * a' i + (1-θ) * ((a i - θ*a' i)/(1-θ)) = a i
      rw [mul_div_cancel₀ _ hθ'.ne']
      ring
    · change θ * s + (1-θ) * 0 = t
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hs.ne']
  have hconc := hc.2 (show (a',s) ∈ domain ι from ⟨ha',hs.le⟩)
    (show (b,0) ∈ domain ι from ⟨hb',le_rfl⟩) hθ.le hθ'.le (by ring)
  rw [he, h0 _ hb', smul_zero, add_zero, smul_eq_mul] at hconc
  have hlow : F (a',s) / s ≤ F (a,t) / t := by
    rw [le_div_iff₀ ht, div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
    exact hconc
  have hhigh := le_csSup hb (show F (a,t) / t ∈ S from
    ⟨a,fun i => (hA i).trans_le (ha i), t, ht, rfl⟩)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end ProofAtlas.FPP.Interpolation
