module

public import ProofAtlas.FPP.Paths
public import ProofAtlas.FPP.Enumeration
public import ProofAtlas.FPP.CellIndependence

/-! # Exact finite sums for arbitrary local observations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
namespace Rounding

variable {n : ℕ}

def weigh (S : Finset Bond) (s : S → Index n) (e : Bond) : ℚ :=
  if he : e ∈ S then value (s ⟨e, he⟩) else 0

def localSum (c : Counts n) (S : Finset Bond) (f : (S → Index n) → ℚ) : ℚ :=
  ∑ s, f s * ∏ i, weight c (s i)

noncomputable section

def fill (S : Finset Bond) (v : S → ℝ≥0) (e : Bond) : ℝ≥0 :=
  if he : e ∈ S then v ⟨e, he⟩ else 0

theorem fill_measurable (S : Finset Bond) : Measurable (fill S) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ S
  · simp only [fill, dite_eq_left he]
    exact measurable_pi_apply _
  · simp only [fill, dite_eq_right he]
    exact measurable_const

def weighReal (S : Finset Bond) (s : S → Index n) := fill S (atom ∘ s)

theorem weigh_coe (S : Finset Bond) (s : S → Index n) (e : Bond) :
    (weigh S s e : ℝ) = weighReal S s e := by
  by_cases he : e ∈ S <;> simp [weigh, weighReal, fill, he, atom, value]

theorem sum_weigh (S : Finset Bond) (s : S → Index n) (l : List Bond) :
    ((l.map (weigh S s)).sum : ℝ) = ((l.map (weighReal S s)).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, NNReal.coe_add,
      weigh_coe, ih]

theorem localSum_eq (hn : 0 < n) (c : {c // c ∈ enumerate n}) (S : Finset Bond)
    (f : (S → Index n) → ℚ) (g : (Bond → ℝ≥0) → ℝ≥0) (h : Measurable g)
    (hS : ∀ w v, EqOn w v (S : Set Bond) → g w = g v)
    (hf : ∀ s, (f s : ℝ) = g (weighReal S s)) :
    (localSum c.val S f : ℝ) = (∫⁻ w, ↑(g w) ∂field (decode hn c).val).toReal := by
  let ρ := (decode hn c).val
  let μ := Measure.pi (fun _ : S ↦ ρ.toMeasure)
  have hp : HasLaw (fun w (e : S) ↦ w e) μ (field ρ) :=
    ((field_indep ρ).precomp (Subtype.val_injective (p := fun e ↦ e ∈ S))).hasLaw_pi
      (μ := fun _ ↦ ρ.toMeasure) (fun e ↦ field_eval ρ e)
  have hg : (∫⁻ w, ↑(g w) ∂field ρ) = ∫⁻ v, ↑((g ∘ fill S) v) ∂μ := by
    rw [← hp.lintegral_comp (h.comp (fill_measurable _)).coe_nnreal_ennreal.aemeasurable]
    apply lintegral_congr
    intro w
    simp only [Function.comp_apply]
    exact congrArg ENNReal.ofNNReal (hS _ _ (fun e he ↦ by
      change e ∈ S at he
      simp [fill,he]))
  rw [hg]
  unfold μ ρ
  rw [atomic_integral hn (decode_measure hn c).symm (g ∘ fill S), ENNReal.coe_toReal,
    NNReal.coe_sum, localSum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Rat.cast_mul, hf, NNReal.coe_mul, Rat.cast_prod, NNReal.coe_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simp [weight, coeff]

open Classical in
theorem localSum_event (hn : 0 < n) (c : {c // c ∈ enumerate n}) (S : Finset Bond)
    (f : (S → Index n) → ℚ) {E : Set (Bond → ℝ≥0)} (hE : localEvent (S : Set Bond) E)
    (hf : ∀ s, f s = if weighReal S s ∈ E then 1 else 0) :
    (localSum c.val S f : ℝ) = (field (decode hn c).val E).toReal := by
  let g := E.indicator fun _ ↦ (1 : ℝ≥0)
  have hm : Measurable g := measurable_const.indicator hE.1
  have he : ∀ w v, EqOn w v (S : Set Bond) → g w = g v := by
    intro w v hwv
    have iffmem : w ∈ E ↔ v ∈ E := ⟨hE.2 w v hwv, hE.2 v w hwv.symm⟩
    simp [g, Set.indicator, iffmem]
  have he' (s : S → Index n) : (f s : ℝ) = g (weighReal S s) := by
    rw [hf]
    by_cases hy : weighReal S s ∈ E <;> simp [g,hy]
  rw [localSum_eq hn c S f g hm he he']
  simp only [g, ENNReal.coe_indicator, ENNReal.coe_one, lintegral_indicator hE.1,
    setLIntegral_one]

end
end Rounding

end ProofAtlas.FPP.Lattice
