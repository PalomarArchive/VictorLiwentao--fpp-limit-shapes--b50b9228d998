module

public import ProofAtlas.FPP.Scaling
public import Mathlib.Probability.StrongLaw

/-! # Directional convergence of passage times
First bound positive deviations by the costs of translated finite graph
crossings. Grouping disjoint translations allows the law of large numbers.
The negative deviations then follow from convergence of the means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

abbrev Environment := Bond → ℝ≥0

variable {b : ℕ} {u v z : Vertex}

def travel (z : Vertex) (w : Environment) : ℝ := passageTime z w

theorem travel_nonneg (z : Vertex) (w : Environment) : 0 ≤ travel z w := NNReal.coe_nonneg _

@[fun_prop] theorem travel_measurable (z : Vertex) : Measurable (travel z) :=
  (passageTime_upperSemicontinuous z).measurable.coe_nnreal_real

theorem travel_integrable (ν : normalizedLaws) (z : Vertex) : Integrable (travel z) (field ν.val) :=
  ⟨(travel_measurable _).aestronglyMeasurable,
    hasFiniteIntegral_iff_ofNNReal.mpr (lt_top_iff_ne_top.mpr (expected_ne_top ν z))⟩

theorem travel_integral (ν : normalizedLaws) (z : Vertex) :
    (∫ w, travel z w ∂field ν.val) = meanTime ν z := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (travel_nonneg z))
    (travel_measurable z).aestronglyMeasurable]
  simp [travel, meanTime, expected]

theorem travel_add (x y : Vertex) (w : Environment) :
    travel (x+y) w ≤ travel x w + travel y (shift x w) := by
  exact_mod_cast passageTime_add x y w

def boxCost (b : ℕ) (z : Vertex) (u : Vertex) (w : Environment) : ℝ :=
  boxTime b z (shift u w)

theorem boxCost_integrable (ν : normalizedLaws) (u : Vertex) (hb : radius z + 2 ≤ b) :
    Integrable (boxCost b z u) (field ν.val) := by
  have hk : (1458 * ↑(radius z) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by simp)
  have hint : Integrable (fun w ↦ (boxTime b z w : ℝ)) (field ν.val) :=
    ⟨(boxTime_continuous hb).measurable.coe_nnreal_real.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofNNReal.mpr
        ((boxTime_lintegral_le ν hb).trans_lt (lt_top_iff_ne_top.mpr hk))⟩
  exact (shift_measurePreserving ν.val u).hasLaw.integrable_comp hint

theorem boxCost_integral (ν : normalizedLaws) (u : Vertex) (hb : radius z + 2 ≤ b) :
    (∫ w, boxCost b z u w ∂field ν.val) = finiteMean b z ν := by
  have hm := (boxTime_continuous hb).measurable.coe_nnreal_real.aestronglyMeasurable (μ := field ν.val)
  refine ((shift_measurePreserving ν.val u).hasLaw.integral_comp hm).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ ↦ NNReal.coe_nonneg _)) hm,
    finiteMean_eq ν hb]
  simp

theorem boxCost_identDistrib (ν : normalizedLaws) (u v : Vertex) (hb : radius z + 2 ≤ b) :
    IdentDistrib (boxCost b z u) (boxCost b z v) (field ν.val) (field ν.val) := by
  have hu := shift_measurePreserving ν.val u
  have hv := shift_measurePreserving ν.val v
  have h : IdentDistrib (shift u) (shift v) (field ν.val) (field ν.val) :=
    ⟨hu.measurable.aemeasurable, hv.measurable.aemeasurable, hu.map_eq.trans hv.map_eq.symm⟩
  exact h.comp (boxTime_continuous hb).measurable.coe_nnreal_real

def shiftedEdges (b : ℕ) (u : Vertex) := reindex (frame u false false) '' boxEdges b

theorem shiftedEdges_disjoint (h : 2*b < radius (u-v)) :
    Disjoint (shiftedEdges b u) (shiftedEdges b v) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨x,y,hx,hy,_,rfl⟩,rfl⟩ ⟨_,⟨x',y',hx',hy',_,rfl⟩,he⟩
  have he' : s(v+x',v+y') = s(u+x,u+y) := he
  have hd (p q : Vertex) (hp : radius p ≤ b) (hq : radius q ≤ b)
      (heq : v+p = u+q) : False := by
    have hsub : u-v = p-q := sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm _ _))
    have hle := norm_sub_le (point p) (point q)
    rw [← point_sub, point_norm, point_norm, point_norm] at hle
    have hle' : radius (p-q) ≤ radius p + radius q := by exact_mod_cast hle
    rw [hsub] at h
    omega
  rcases Sym2.eq_iff.mp he' with ⟨h1,_⟩ | ⟨h1,_⟩
  · exact hd _ _ hx' hx h1
  · exact hd _ _ hx' hy h1

/-- Projection from the shifted finite coordinate block to the base box. -/
def extract (b : ℕ) (u : Vertex) (w : shiftedEdges b u → ℝ≥0) (e : boxEdges b) : ℝ≥0 :=
  w ⟨_, mem_image_of_mem _ e.property⟩

theorem boxCost_indep (ν : normalizedLaws) (hb : radius z + 2 ≤ b)
    (h : 2*b < radius (u-v)) : IndepFun (boxCost b z u) (boxCost b z v) (field ν.val) := by
  have hproj := (field_indep ν.val).indepFun_set _ _ (shiftedEdges_disjoint h)
    (fun i ↦ measurable_pi_apply i)
  let f (p : Vertex) (w : shiftedEdges b p → ℝ≥0) := (finiteTime b z (extract b p w) : ℝ)
  have hm (p : Vertex) : Measurable (f p) :=
    (finiteTime_continuous hb).measurable.coe_nnreal_real.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have heq (p : Vertex) : boxCost b z p =
      f p ∘ (fun (w : Environment) (i : shiftedEdges b p) ↦ w i) := by
    funext w
    exact congrArg NNReal.toReal (finiteTime_restrict hb (shift p w)).symm
  rw [heq u, heq v]
  exact hproj.comp (hm _) (hm _)

/-- Separate segments by more than the diameter of their boxes. -/
def stride (b : ℕ) := 2*b+1

def start (z : Vertex) (b r i : ℕ) := (i*stride b + r) • z

theorem start_far (hz : 0 < radius z) (b r : ℕ) {i j : ℕ} (hij : i ≠ j) :
    2*b < radius (start z b r i - start z b r j) := by
  have h (p q : ℕ) (hpq : p < q) : 2*b < radius (start z b r q - start z b r p) := by
    have hsum : start z b r q = ((q-p)*stride b) • z + start z b r p := by
      unfold start
      rw [← add_smul, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hpq.le]
    rw [hsum, add_sub_cancel_right, radius_nsmul]
    have hx : stride b ≤ (q-p)*stride b :=
      Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hpq)
    exact lt_of_lt_of_le (show 2*b < stride b by unfold stride; omega)
      (hx.trans (Nat.le_mul_of_pos_right _ hz))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := h i j hlt
    rwa [show radius (start z b r i - start z b r j) =
      radius (start z b r j - start z b r i) by simp [radius]; omega]
  · exact h j i hgt

def block (b : ℕ) (z : Vertex) (r i : ℕ) := boxCost b z (start z b r i)

theorem block_lln (ν : normalizedLaws) (hz : 0 < radius z)
    (hb : radius z + 2 ≤ b) (r : ℕ) :
    Tendsto (fun n ↦ ∫ w, |(∑ i ∈ Finset.range n, block b z r i w) / (n : ℝ)
      - finiteMean b z ν| ∂field ν.val) atTop (𝓝 0) := by
  have h := strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top (block b z r)
    (memLp_one_iff_integrable.mpr (boxCost_integrable ν _ hb))
    (fun _ _ hij ↦ boxCost_indep ν hb (start_far hz b r hij))
    (fun _ ↦ boxCost_identDistrib ν _ _ hb)
  have hc : Tendsto ENNReal.toReal (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_toReal ENNReal.zero_ne_top
  apply (hc.comp h).congr
  intro n
  have hm (i : ℕ) : Integrable (block b z r i) (field ν.val) :=
    boxCost_integrable ν _ hb
  have hint := ((integrable_finsetSum (Finset.range n) (fun i _ ↦ hm i)).const_mul ((n : ℝ)⁻¹)).sub
    (integrable_const (finiteMean b z ν))
  simp only [Function.comp_apply, smul_eq_mul, block, boxCost_integral ν _ hb]
  have hsm : AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, boxCost b z (start z b r i) ω - finiteMean b z ν) (field ν.val) :=
    hint.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hsm,
    ← integral_norm_eq_lintegral_enorm hsm]
  simp only [Real.norm_eq_abs, div_eq_inv_mul]

theorem block_sum (f : ℕ → ℝ) (n d : ℕ) :
    ∑ i ∈ Finset.range (n*d), f i =
      ∑ r ∈ Finset.range d, ∑ i ∈ Finset.range n, f (i*d+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]

theorem travel_zero (w : Environment) : travel 0 w = 0 := by
  have h := passageTime_le (Trip.stay (w := w) (x := 0) (b := 0) (by simp [radius]))
  exact le_antisymm (by exact_mod_cast h) (travel_nonneg _ _)

theorem travel_le_sum (hb : radius z + 2 ≤ b) (n : ℕ) (w : Environment) :
    travel (n • z) w ≤ ∑ i ∈ Finset.range n, boxCost b z (i • z) w := by
  induction n with
  | zero => simp [travel_zero]
  | succ n ih =>
    rw [succ_nsmul, Finset.sum_range_succ]
    refine (travel_add _ _ w).trans (add_le_add ih ?_)
    exact NNReal.coe_le_coe.mpr (passageTime_le_boxTime hb _)

theorem travel_le_blocks (hb : radius z + 2 ≤ b) (n : ℕ) (w : Environment) :
    travel ((n*stride b) • z) w ≤
      ∑ r ∈ Finset.range (stride b), ∑ i ∈ Finset.range n, block b z r i w := by
  refine (travel_le_sum hb (n*stride b) w).trans_eq ?_
  exact block_sum (fun j ↦ boxCost b z (j • z) w) n (stride b)

end ProofAtlas.FPP.Lattice
