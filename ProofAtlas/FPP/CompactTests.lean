module

public import ProofAtlas.FPP.Row
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Inverting finite rational interval tests for compact profile families

This is the deterministic compactness argument in §5. The tests depend
only on finite rational data and samples. A compact set of parameters
is used to *prove* what a passing test means.

The lemmas apply to any continuous family satisfying the displayed
coverage and approximation conditions. The construction and verification
of such data for the first-passage time constant is a separate problem.
-/

@[expose] public section

namespace ProofAtlas.FPP

open Filter Topology Finset

/-- One finite test, with a point list and a rational interval table. -/
structure Test (X : Type*) where
  V : Type
  R : Type
  finV : Fintype V
  finR : Fintype R
  nonempty : Nonempty R
  point : V → X
  lo : R → V → ℚ
  hi : R → V → ℚ

attribute [instance] Test.finV Test.finR Test.nonempty

variable {X D : Type*}

/-- Paper level `k+1`. The objective contains no profile or unknown parameter. -/
noncomputable def Test.value (T : Test X) (k : ℕ) (g : X → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun r =>
    rowValue (↑(k + 1 : ℕ)) (T.lo r) (T.hi r) (g ∘ T.point)

/-- Every sampled profile value is in the interval of that row. -/
def Test.Contains (T : Test X) (r : T.R) (f : X → ℝ) : Prop :=
  ∀ i, (T.lo r i : ℝ) ≤ f (T.point i) ∧ f (T.point i) ≤ T.hi r i

private theorem level_pos (k : ℕ) : 0 < (↑(k + 1 : ℕ) : ℚ) := by
  exact_mod_cast Nat.succ_pos k

/-- Simultaneous interval coverage bounds the minimum over rows. -/
theorem Test.value_le (T : Test X) (k : ℕ) {g f : X → ℝ} {r : T.R}
    (hr : T.Contains r f) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ x, g x = c * f x) :
    T.value k g ≤ c := by
  apply (inf'_le_iff _).mpr
  refine ⟨r, mem_univ _, rowValue_le_of_cover (level_pos k) _ _ _ hc (fun i => ?_)⟩
  rw [Function.comp_apply, hg]
  exact ⟨mul_le_mul_of_nonneg_left (hr i).1 hc, mul_le_mul_of_nonneg_left (hr i).2 hc⟩

/-- The row enclosing the witness profile gives (5.4) simultaneously at all samples. -/
theorem Test.approximate (T : Test X) (k : ℕ) (g : X → ℝ) (μ : D → X → ℝ)
    (rows : ∀ r, ∃ d, T.Contains r (μ d)) {η B : ℝ}
    (width : ∀ r i, (T.hi r i : ℝ) - T.lo r i ≤ η) (pass : T.value k g ≤ B) :
    ∃ c ∈ Set.Icc (0 : ℝ) B, ∃ d, ∀ i,
      |g (T.point i) - c * μ d (T.point i)| ≤ (B - c) / (↑(k + 1 : ℕ) : ℝ) + c * η := by
  obtain ⟨r, _, hr⟩ := (inf'_le_iff _).mp pass
  obtain ⟨d, hd⟩ := rows r
  obtain ⟨c, hc, hcB, he⟩ := rowValue_error (level_pos k) (T.lo r) (T.hi r)
    (g ∘ T.point) (μ d ∘ T.point) hd (width r) hr
  refine ⟨c, ⟨hc, hcB⟩, d, fun i => ?_⟩
  simpa only [Function.comp_apply, Rat.cast_natCast] using he i

variable [TopologicalSpace X]

/-- Data to verify for a sequence of tests. Each row contains a genuine
profile and each profile is covered by *one* row at each level. -/
structure Covers (T : ℕ → Test X) (μ : D → X → ℝ) (η : ℕ → ℝ) : Prop where
  cover : ∀ k d, ∃ r, (T k).Contains r (μ d)
  witness : ∀ k r, ∃ d, (T k).Contains r (μ d)
  width : ∀ k r i, ((T k).hi r i : ℝ) - (T k).lo r i ≤ η k
  gap : Tendsto η atTop (𝓝 0)
  grid : ∀ x : X, ∃ v : ∀ k, (T k).V, Tendsto (fun k => (T k).point (v k)) atTop (𝓝 x)

variable {T : ℕ → Test X} {μ : D → X → ℝ} {η : ℕ → ℝ} {g : X → ℝ}

/-- Scales that realize the full target on a member of the family. -/
def scales (μ : D → X → ℝ) (g : X → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ d, ∀ x, g x = c * μ d x}

theorem Covers.necessary (H : Covers T μ η) {c : ℝ} (hc : c ∈ scales μ g) (k : ℕ) :
    (T k).value k g ≤ c := by
  obtain ⟨hc, d, he⟩ := hc
  obtain ⟨r, hr⟩ := H.cover k d
  exact (T k).value_le k hr hc he

variable [TopologicalSpace D] [CompactSpace D] [FirstCountableTopology D]

/-- A budget met infinitely often works for the entire profile. Both
the scale and the parameter are extracted *before* the direction is fixed. -/
theorem Covers.realize (H : Covers T μ η) (hμ : Continuous (Function.uncurry μ))
    (hg : Continuous g) {B : ℝ} (h : ∃ᶠ k in atTop, (T k).value k g ≤ B) :
    ∃ c ∈ scales μ g, c ≤ B := by
  obtain ⟨f, hf, hpass⟩ := subseq_forall_of_frequently
    (x := id) (p := fun k => (T k).value k g ≤ B) tendsto_id h
  change Tendsto f atTop atTop at hf
  choose c hc d he using fun j =>
    (T (f j)).approximate (f j) g μ (H.witness (f j)) (H.width (f j)) (hpass j)
  have hcompact : IsCompact (Set.Icc (0 : ℝ) B ×ˢ (Set.univ : Set D)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨a, u⟩, ⟨⟨ha, haB⟩, _⟩, φ, hφ, ht⟩ :=
    hcompact.tendsto_subseq (x := fun j => (c j, d j)) (fun j => ⟨hc j, Set.mem_univ _⟩)
  have hca : Tendsto (fun j => c (φ j)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp ht
  have hdu : Tendsto (fun j => d (φ j)) atTop (𝓝 u) := (continuous_snd.tendsto _).comp ht
  have hlevels : Tendsto (fun j => f (φ j)) atTop atTop := hf.comp hφ.tendsto_atTop
  have hn : Tendsto (fun j => (↑(f (φ j) + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hlevels)
  have hright := ((tendsto_const_nhds (x := B) |>.sub hca).div_atTop hn).add
    (hca.mul (H.gap.comp hlevels))
  rw [mul_zero, add_zero] at hright
  refine ⟨a, ⟨ha, u, fun x => ?_⟩, haB⟩
  obtain ⟨v, hv⟩ := H.grid x
  have hx := hv.comp hlevels
  have hleft := (((hg.tendsto x).comp hx).sub
    (hca.mul ((hμ.tendsto (u, x)).comp (hdu.prodMk_nhds hx)))).abs
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto' hleft hright (fun j => he (φ j) (v (f (φ j))))

/-- At every fixed budget the finite tests are jointly exact. -/
theorem Covers.budget_iff (H : Covers T μ η) (hμ : Continuous (Function.uncurry μ))
    (hg : Continuous g) (B : ℝ) :
    (∀ k, (T k).value k g ≤ B) ↔ ∃ c ∈ scales μ g, c ≤ B := by
  constructor
  · exact fun h => H.realize hμ hg (Frequently.of_forall h)
  · rintro ⟨_, hc, hle⟩ k
    exact (H.necessary hc k).trans hle

/-- Boundedness criterion, minimum attainment, and convergence in the finite case. -/
theorem Covers.attainment (H : Covers T μ η) (hμ : Continuous (Function.uncurry μ))
    (hg : Continuous g) (h : BddAbove (Set.range fun k => (T k).value k g)) :
    IsLeast (scales μ g) (sSup (Set.range fun k => (T k).value k g)) ∧
    Tendsto (fun k => (T k).value k g) atTop (𝓝 (sSup (Set.range fun k => (T k).value k g))) := by
  let S := Set.range fun k => (T k).value k g
  have lower : ∀ c ∈ scales μ g, sSup S ≤ c := by
    intro c hc
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    exact H.necessary hc k
  have bound : ∀ k, (T k).value k g ≤ sSup S := fun k => le_csSup h ⟨k, rfl⟩
  obtain ⟨c, hc, hle⟩ := (H.budget_iff hμ hg _).mp bound
  have heq : sSup S = c := le_antisymm (lower c hc) hle
  refine ⟨⟨heq.symm ▸ hc, fun b hb => lower b hb⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    by_contra hn
    obtain ⟨d, hd, hdb⟩ := H.realize hμ hg
      ((not_eventually.mp hn).mono (fun _ hk => le_of_not_gt hk))
    exact hb.not_ge ((lower d hd).trans hdb)
  · exact fun _ hb => Eventually.of_forall fun k => (bound k).trans_lt hb

/-- If there is no realization, the tests tend to positive infinity. -/
theorem Covers.diverge (H : Covers T μ η) (hμ : Continuous (Function.uncurry μ))
    (hg : Continuous g) (h : scales μ g = ∅) :
    Tendsto (fun k => (T k).value k g) atTop atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  by_contra hn
  obtain ⟨d, hd, _⟩ := H.realize (B := b) hμ hg
    ((not_eventually.mp hn).mono (fun _ hk => (lt_of_not_ge hk).le))
  rw [h] at hd
  exact hd

end ProofAtlas.FPP
