module

public import ProofAtlas.FPP.LayerMetric
public import Mathlib.Topology.UnitInterval

/-!
# Infinite interpolation and a Hilbert cube of shapes

Every measured direction is fitted simultaneously. At directions below
the accumulation point the minimum atom suffices for contact. Above the
accumulation point a smaller measured direction already has strict
excess, so the shape has no further contacts in the fundamental sector.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

theorem Bounded.contact_of_initial {X : ℝ → ℝ} (hX : Bounded X) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (h : ∀ t ≤ (contactThreshold s : ℝ), X t = 1) :
    sample X s = 1 := by
  obtain ⟨M,hM⟩ := hX.upper
  have hm : ∀ᵐ t ∂Rounding.uniform, (X t).toNNReal ∈ Icc 1 M.toNNReal :=
    ae_of_all _ fun t ↦ ⟨Real.one_le_toNNReal.mpr (hX.lower t),
      Real.toNNReal_le_toNNReal (hM t)⟩
  rw [sample, contact_iff_twoPoint hX.meas.real_toNNReal hX.law hs hm, twoPoint_contact_iff hs]
  apply ENNReal.coe_le_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← hX.law.map_eq,
    Measure.map_apply hX.meas.real_toNNReal (measurableSet_singleton _),
    ← Rounding.uniform_le (contactThreshold_le_one hs)]
  exact measure_mono fun t ht ↦ Real.toNNReal_eq_one.mpr (h t ht)

variable {A : Initial} {ε r : ℝ} {b : ℕ → ℝ}

theorem Samples.full_contact (S : Samples A) (T : Scales S.response ε)
    (ht : Tendsto S.s atTop (𝓝 r)) (hb : b ∈ cube ℕ)
    (he : ∀ j, 1 < sample (S.full T.τ b) (S.s j))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    sample (S.full T.τ b) s = 1 ↔ s ≤ r := by
  have hr := S.anti.antitone.le_of_tendsto ht
  constructor
  · intro hc
    by_contra! h
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds h)).exists
    exact (he j).not_ge ((lawTime_diamond_mono _ (S.mem j).1 (le_of_lt hj)).trans_eq hc)
  intro h
  apply (S.full_bounded T.pos T.summable (cube_le hb)).contact_of_initial hs
  intro t ht'
  have hle (j) := contactThreshold_mono hs (S.mem j) (h.trans (hr j))
  have hx : t ≤ (A.p : ℝ) := ht'.trans (NNReal.coe_le_coe.mpr ((hle 0).trans S.start))
  have hv (j) : S.flag j t = 0 := S.flag_zero j
    (ht'.trans (NNReal.coe_le_coe.mpr ((hle (j+1)).trans (S.lower j))))
  have hh : t ≤ (1:ℝ) := by simpa using hx.trans (NNReal.coe_le_coe.mpr A.le)
  simp [Samples.full,(A.atom _ hh).mpr hx,hv]

/-- Closed intervals with their product topology. -/
abbrev Data (lo hi : ℕ → ℝ) := (j : ℕ) → Icc (lo j) (hi j)

def dataHomeo {lo hi : ℕ → ℝ} (h : ∀ j, lo j < hi j) :
    (ℕ → unitInterval) ≃ₜ Data lo hi :=
  Homeomorph.piCongrRight fun j ↦ (iccHomeoI (lo j) (hi j) (h j)).symm

namespace Scales
variable {F : Responses} (T : Scales F ε)

def lo (j : ℕ) := 1 + T.size j * (5/4)
def hi (j : ℕ) := 1 + T.size j * (7/4)

theorem intervals (j : ℕ) : 1 < T.lo j ∧ T.lo j < T.hi j ∧ T.hi j < 1+ε := by
  unfold lo hi
  constructor
  · linarith [T.size_pos j]
  constructor
  · linarith [T.size_pos j]
  linarith [T.size_pos j,T.size_le j,(lt_min_iff.mp (T.term_small j)).2]

def normalized (y : Data T.lo T.hi) : targetCube ℕ :=
  ⟨fun j ↦ ((y j).val-1)/T.size j, fun j ↦ (le_div_iff₀ (T.size_pos j)).mpr
    (by change 5/4 * T.size j ≤ _; unfold lo at *; linarith [(y j).property.1]),
    fun j ↦ (div_le_iff₀ (T.size_pos j)).mpr
    (by change _ ≤ 7/4 * T.size j; unfold hi at *; linarith [(y j).property.2])⟩

theorem normalized_continuous : Continuous T.normalized := by
  unfold normalized
  fun_prop

theorem normalized_eq (y : Data T.lo T.hi) (j : ℕ) :
    1 + T.size j * (T.normalized y).val j = (y j).val := by
  simp only [normalized,mul_div_cancel₀ _ (T.size_pos j).ne']
  ring

end Scales

theorem Samples.realize (S : Samples A) (T : Scales S.response ε)
    (ht : Tendsto S.s atTop (𝓝 r)) :
    ∃ g : Data T.lo T.hi → cube ℕ, Continuous g ∧
      (∀ y j, sample (S.full T.τ (g y).val) (S.s j) = (y j).val) ∧
      (∀ y s, s ∈ Icc (0:ℝ) 1 → (sample (S.full T.τ (g y).val) s = 1 ↔ s ≤ r)) ∧
      IsClosedEmbedding (fun y ↦ compactShape (edgeLaw (S.full T.τ (g y).val))) := by
  obtain ⟨f,hf,hfe⟩ := S.continuous_fit T
  let g := f ∘ T.normalized
  have hg := hf.comp T.normalized_continuous
  have he (y : Data T.lo T.hi) (j : ℕ) :
      sample (S.full T.τ (g y).val) (S.s j) = (y j).val :=
    (hfe (T.normalized y) j).trans (T.normalized_eq y j)
  refine ⟨g,hg,he,fun y s hs ↦ S.full_contact T ht (g y).property (fun j ↦ ?_) hs,?_⟩
  · rw [he]
    exact (T.intervals j).1.trans_le (y j).property.1
  · apply ((S.full_shape_continuous T.pos T.summable).domRestrict.comp hg).isClosedEmbedding
    intro y z h
    have hμ := time_of_compactShape_eq h
    exact funext fun j ↦ Subtype.ext ((he y j).symm.trans
      ((congrFun hμ (diamondPoint (S.s j))).trans (he z j)))

/-- Theorem 1.3 with continuity of the laws in the weak topology and
a closed embedding of the entire product of intervals in the Hausdorff
metric on nonempty compact subsets of the plane. -/
theorem infinite_interpolation {s : ℕ → ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1+ε) ∧
      ∃ ν : Data lo hi → AdmissibleLaw, Continuous ν ∧
        (∀ y, ∀ᵐ (x : ℝ≥0) ∂(ν y).val.toMeasure, (x : ℝ) ∈ Icc 1 (1+ε)) ∧
        (∀ y j, lawTime (ν y) (diamondPoint (s j)) = (y j).val) ∧
        (∀ y t, t ∈ Icc (0:ℝ) 1 → (lawTime (ν y) (diamondPoint t) = 1 ↔ t ≤ r)) ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∃ e : (ℕ → unitInterval) ≃ₜ Data lo hi,
          IsClosedEmbedding (fun x ↦ compactShape (ν (e x))) := by
  have hs (j : ℕ) : s j ∈ Icc (0:ℝ) 1 :=
    ⟨hr.trans (ha.antitone.le_of_tendsto ht j),
      (ha.antitone (Nat.zero_le j)).trans hstart⟩
  let S := samplesOf (A := unit) s hs ha (contactThreshold_le_one (hs 0))
  obtain ⟨T⟩ := S.regular.scales hε
  obtain ⟨g,hg,he,hc,hi⟩ := S.realize T ht
  let e := dataHomeo (fun j ↦ (T.intervals j).2.1)
  refine ⟨T.lo,T.hi,T.intervals,fun y ↦ edgeLaw (S.full T.τ (g y).val),?_,?_,he,hc,hi,
    e,hi.comp e.isClosedEmbedding⟩
  · exact ((S.full_law_continuous T.pos T.summable).mono cube_le).domRestrict.comp hg
  intro y
  have hb := cube_le (g y).property
  have hu (t : ℝ) : S.full T.τ (g y).val t ≤ 1+ε :=
    (S.full_range T.pos T.summable hb t).2.trans
      (add_le_add_right (lt_min_iff.mp T.total).2.le _)
  filter_upwards [(S.full_bounded T.pos T.summable hb).support hu] with x hx
  refine ⟨by exact_mod_cast hx.1,?_⟩
  exact (NNReal.coe_le_coe.mpr hx.2).trans_eq (Real.coe_toNNReal _ (by positivity))

end ProofAtlas.FPP.Interpolation
