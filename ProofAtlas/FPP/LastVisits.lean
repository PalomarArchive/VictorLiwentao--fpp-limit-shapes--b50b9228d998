module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Erasing excursions of marked paths, Lemma 3.1

The input is any finite sequence of marks with arbitrary repetitions of cell
labels. A retained index represents the original segment from that mark to
its *immediate* successor. The next retained mark can be much later.
-/

@[expose] public section

namespace ProofAtlas.FPP

variable {C : Type*}

/-- Last-visit selection starting at `s`, ending at mark `J`. The list records
only retained segment starts. The terminal mark has no outgoing segment. -/
inductive LastVisits (c : ℕ → C) (J : ℕ) : ℕ → List ℕ → Prop
  | done {s} (hs : s ≤ J) (he : c J = c s) : LastVisits c J s []
  | step {s i l} (hs : s ≤ i) (hi : i < J) (he : c i = c s)
      (last : ∀ j, i < j → j ≤ J → c j ≠ c i)
      (tail : LastVisits c J (i+1) l) : LastVisits c J s (i :: l)

namespace LastVisits

variable {J s : ℕ} {c : ℕ → C} {l : List ℕ}

/-- The recursion is total, even if the initial label recurs at the endpoint. -/
theorem exists_list (c : ℕ → C) {s : ℕ} (hs : s ≤ J) : ∃ l, LastVisits c J s l := by
  classical
  let S := (Finset.Icc s J).filter fun i => c i = c s
  have hne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hs⟩, rfl⟩⟩
  let i := S.max' hne
  have hmem : i ∈ S := S.max'_mem hne
  obtain ⟨hij, he⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hsi, hi⟩ := Finset.mem_Icc.mp hij
  rcases hi.eq_or_lt with h | h
  · exact ⟨[], done hs (by rw [← h]; exact he)⟩
  obtain ⟨l, hl⟩ := exists_list c (s := i+1) h
  refine ⟨i :: l, step hsi h he ?_ hl⟩
  intro j hij hj hji
  have hjmem : j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hsi.trans hij.le, hj⟩, hji.trans he⟩
  exact hij.not_ge (Finset.le_max' S j hjmem)
termination_by J - s
decreasing_by
  change J - (i + 1) < J - s
  omega

theorem bounds (h : LastVisits c J s l) : ∀ i ∈ l, s ≤ i ∧ i < J := by
  induction h with
  | done => simp
  | @step s i l hs hi _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨hs, hi⟩
    · exact ⟨hs.trans ((Nat.le_succ _).trans (ih j hj).1), (ih j hj).2⟩

theorem head (h : LastVisits c J s l) : ∀ j ∈ (l ++ [J]).head?, c j = c s := by
  cases h with
  | done _ he => simpa using he
  | step _ _ he => simpa using he

/-- The selected indices are strictly increasing and their labels are
pairwise distinct, including the terminal label. -/
theorem ordered (h : LastVisits c J s l) :
    (l ++ [J]).Pairwise (fun i j => i < j ∧ c i ≠ c j) := by
  induction h with
  | done => exact List.pairwise_singleton _ _
  | @step s i l hs hi he last tail ih =>
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun j hj => ?_, ih⟩
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨hij, hjJ⟩ := tail.bounds j hj
      exact ⟨hij, (last j hij hjJ.le).symm⟩
    · obtain rfl := List.mem_singleton.mp hj
      exact ⟨hi, (last _ hi le_rfl).symm⟩

theorem distinct (h : LastVisits c J s l) : ((l ++ [J]).map c).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.ordered.imp fun hij => hij.2

/-- Every transition constraint between successive cell labels survives
last-visit selection. In particular one may use the allowed step bound. -/
theorem chain (h : LastVisits c J s l) {R : C → C → Prop}
    (hr : ∀ i < J, R (c i) (c (i+1))) :
    ((l ++ [J]).map c).IsChain R := by
  rw [List.isChain_map]
  induction h with
  | done => exact List.isChain_singleton _
  | @step s i l hs hi he last tail ih =>
    rw [List.cons_append, List.isChain_cons]
    exact ⟨fun j hj => by rw [tail.head j hj]; exact hr i hi, ih⟩

/-- Nonnegative costs allow omitted segments to be discarded. -/
theorem cost_le (h : LastVisits c J s l) (t : ℕ → ℝ) (ht : ∀ j < J, 0 ≤ t j) :
    (l.map t).sum ≤ ∑ j ∈ Finset.range J, t j := by
  have hn := (List.Nodup.of_map c h.distinct).of_append_left
  rw [← List.sum_toFinset t hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_range.mpr (h.bounds j (List.mem_toFinset.mp hj)).2)
    (fun j hj _ => ht j (Finset.mem_range.mp hj))

variable {E : Type*} [NormedAddCommGroup E]
variable {x : ℕ → E} {z : E} {ℓ R : ℝ}

/-- Equation (3.3), including the initial gap, joins and final remainder. -/
theorem displacement (h : LastVisits c J s l)
    (cell : ∀ i j, c i = c j → ‖x i - x j‖ ≤ ℓ) (endpt : ‖z - x J‖ ≤ R) :
    ‖z - x s - (l.map fun i => x (i+1) - x i).sum‖ ≤
      ((l.length : ℝ) + 1) * ℓ + R := by
  induction h with
  | @done s _ he =>
    simp only [List.map_nil, List.sum_nil, sub_zero, List.length_nil, Nat.cast_zero,
      zero_add, one_mul]
    rw [show z - x s = (x J - x s) + (z - x J) by abel]
    exact (norm_add_le _ _).trans (add_le_add (cell _ _ he) endpt)
  | @step s i l _ _ he _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    let u := (l.map fun j => x (j+1) - x j).sum
    rw [show z - x s - (x (i+1) - x i + u) =
      (x i - x s) + (z - x (i+1) - u) by abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add (cell _ _ he) ih).trans
    linarith only

/-- A far endpoint forces many retained segments, independently of the
number of discarded returns. -/
theorem extent (h : LastVisits c J s l)
    (cell : ∀ i j, c i = c j → ‖x i - x j‖ ≤ ℓ) (endpt : ‖z - x J‖ ≤ R)
    (stepSize : ∀ i < J, ‖x (i+1) - x i‖ ≤ R) :
    ‖z - x s‖ ≤ ((l.length : ℝ) + 1) * (ℓ + R) := by
  have hinj := (List.Nodup.of_map c h.distinct).of_append_left
  let u := (l.map fun j => x (j+1) - x j).sum
  have hu : ‖u‖ ≤ l.length * R := by
    unfold u
    rw [← List.sum_toFinset _ hinj]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ => R)
      (fun j hj => stepSize j (h.bounds j (List.mem_toFinset.mp hj)).2)).trans
    rw [Finset.sum_const, List.toFinset_card_of_nodup hinj, nsmul_eq_mul]
  calc
    _ = ‖(z - x s - u) + u‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (h.displacement cell endpt) hu).trans
      (by linarith only))


variable [NormedSpace ℝ E]
variable {a δ : ℝ} {t : ℕ → ℝ}

/-- Cost accounting before imposing the bound on the number of bad starts.
A path pays the whole positive surplus at each good start. A bad start can
lose at most `(a + δ)R`, regardless of the length of the excursion. -/
theorem tally (h : LastVisits c J s l) (q : E →ₗ[ℝ] ℝ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖)
    (cell : ∀ i j, c i = c j → ‖x i - x j‖ ≤ ℓ) (endpt : ‖z - x J‖ ≤ R)
    (stepSize : ∀ i < J, ‖x (i+1) - x i‖ ≤ R)
    (ht : ∀ i < J, 0 ≤ t i) (bad : C → Bool)
    (good : ∀ i < J, bad (c i) = false → q (x (i+1) - x i) + δ * R ≤ t i) :
    q (z - x s) + l.length * δ * R ≤ (l.map t).sum +
      (l.filter (bad ∘ c)).length * (a + δ) * R + a * (((l.length : ℝ) + 1) * ℓ + R) := by
  have hcell (i j : ℕ) (he : c i = c j) :
      q (x i) - q (x j) ≤ a * ℓ := by
    rw [← map_sub]
    exact (hq _).trans (mul_le_mul_of_nonneg_left (cell i j he) ha)
  induction h with
  | @done s _ he =>
    have hend := (hq _).trans (mul_le_mul_of_nonneg_left endpt ha)
    rw [map_sub] at hend
    simp only [map_sub, List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.map_nil,
      List.sum_nil, List.filter_nil, zero_add, one_mul]
    linarith only [hend, hcell _ _ he]
  | @step s i l _ hi he _ _ ih =>
    rw [map_sub] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases hb : bad (c i) with
    | false =>
      have hgood := good i hi hb
      rw [map_sub] at hgood
      rw [List.filter_cons_of_neg (by simp [hb])]
      linarith only [ih, hcell _ _ he, hgood]
    | true =>
      have hbad := (hq _).trans (mul_le_mul_of_nonneg_left (stepSize i hi) ha)
      rw [map_sub] at hbad
      rw [List.filter_cons_of_pos (by simp [hb]), List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [ih, hcell _ _ he, hbad, ht i hi]

/-- Deterministic conclusion used after the bad-cell counting estimate.
The hypotheses `separation` and `few` are (3.1) with divisions cleared. -/
theorem lower_bound (h : LastVisits c J s l) (q : E →ₗ[ℝ] ℝ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖)
    (cell : ∀ i j, c i = c j → ‖x i - x j‖ ≤ ℓ) (endpt : ‖z - x J‖ ≤ R)
    (stepSize : ∀ i < J, ‖x (i+1) - x i‖ ≤ R)
    (ht : ∀ i < J, 0 ≤ t i) (bad : C → Bool)
    (good : ∀ i < J, bad (c i) = false → q (x (i+1) - x i) + δ * R ≤ t i)
    (separation : 4 * a * ℓ ≤ δ * R)
    (few : 2 * (a + δ) * (l.filter (bad ∘ c)).length ≤ δ * l.length) :
    q (z - x s) - a * (ℓ + R) ≤ ∑ i ∈ Finset.range J, t i := by
  have hR : 0 ≤ R := (norm_nonneg _).trans endpt
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans (cell s s rfl)
  have hs := mul_le_mul_of_nonneg_left separation (Nat.cast_nonneg (α := ℝ) l.length)
  have hf := mul_le_mul_of_nonneg_right few hR
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) (mul_nonneg ha hℓ)
  have htally := h.tally q ha hq cell endpt stepSize ht bad good
  linarith only [htally, h.cost_le t ht, hs, hf, hpos]

end LastVisits
end ProofAtlas.FPP
