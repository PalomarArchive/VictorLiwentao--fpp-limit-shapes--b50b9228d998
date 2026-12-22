module

public import ProofAtlas.FPP.Parity
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Poincaré–Miranda and Brouwer for finite real boxes

Use the mixed-cell lemma on increasingly fine grids. Each component
changes weak sign in one common cell. Uniform continuity makes the norm
of the function arbitrarily small, and compactness supplies an exact zero.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP
open Set

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {f : (ι → ℝ) → (ι → ℝ)}

namespace Cubical

def location (a b : ι → ℝ) (n : ℕ) (x : Grid ι) : ι → ℝ :=
  fun i => a i + x i * ((b i - a i) / n)

variable {n : ℕ} {x y : Grid ι}

omit [Fintype ι] in
theorem low_location (a b : ι → ℝ) {i : ι} (hi : x i = 0) : location a b n x i = a i := by
  simp [location,hi]

omit [Fintype ι] in
theorem high_location (a b : ι → ℝ) (hn : 0 < n) {i : ι} (hi : x i = n) :
    location a b n x i = b i := by
  rw [location,hi,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),add_sub_cancel]

omit [Fintype ι] in
theorem location_mem (h : a ≤ b) (hn : 0 < n) (hx : ∀ i, x i ≤ n) :
    location a b n x ∈ Icc a b := by
  have ht (i : ι) : 0 ≤ (b i-a i)/n := div_nonneg (sub_nonneg.mpr (h i)) (by positivity)
  refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg (by positivity) (ht i)),fun i => ?_⟩
  have hh : (x i:ℝ) ≤ n := by exact_mod_cast hx i
  refine (add_le_add (le_refl (a i)) (mul_le_mul_of_nonneg_right hh (ht i))).trans ?_
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),add_sub_cancel]

theorem close_location [DecidableEq ι] (h : a ≤ b) (hy : cell Finset.univ x y)
    {δ : ℝ} (hd : 0 < δ) (hn : ‖b-a‖ / δ < n) :
    dist (location a b n x) (location a b n y) < δ := by
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hd]
  intro i
  have hxy := hy i
  simp only [Finset.mem_univ,ite_true] at hxy
  have h₁ : (x i:ℝ) ≤ y i := by exact_mod_cast hxy.1
  have h₂ : (y i:ℝ) ≤ (x i:ℝ)+1 := by exact_mod_cast hxy.2
  have h₃ : 0 ≤ (b i-a i)/n := div_nonneg (sub_nonneg.mpr (h i)) hn'.le
  have h₄ : (b i-a i)/n < δ := by
    have ha := norm_le_pi_norm (b-a) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at ha
    rw [div_lt_iff₀ hn',mul_comm]
    exact lt_of_le_of_lt ((le_abs_self _).trans ha) ((div_lt_iff₀ hd).mp hn)
  rw [Real.norm_eq_abs,Pi.sub_apply,location,location,add_sub_add_left_eq_sub,
    ← sub_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h₁) h₃)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left h₃ (by linarith)) h₄

/-- Both boundary labels are forced, allowing a zero on either face. -/
def label (a b : ι → ℝ) (f : (ι → ℝ) → (ι → ℝ)) (n : ℕ) (i : ι) (x : Grid ι) : ZMod 2 :=
  if x i = 0 then 0 else if x i = n then 1 else if f (location a b n x) i < 0 then 0 else 1

omit [Fintype ι] in
theorem label_faces (a b : ι → ℝ) (f : (ι → ℝ) → (ι → ℝ)) (hn : 0 < n) :
    Faces n (label a b f n) := by
  intro i y
  constructor <;> intro h <;> simp [label,h,hn.ne']

omit [Fintype ι] in
theorem label_sign (h : a ≤ b)
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ f x i)
    (hn : 0 < n) (hx : ∀ i, x i ≤ n) (i : ι) :
    (label a b f n i x = 0 ∧ f (location a b n x) i ≤ 0) ∨
    (label a b f n i x = 1 ∧ 0 ≤ f (location a b n x) i) := by
  unfold label
  split
  next he => exact Or.inl ⟨rfl,hl _ (location_mem h hn hx) i (low_location _ _ he)⟩
  split
  next he => exact Or.inr ⟨rfl,hr _ (location_mem h hn hx) i (high_location _ _ hn he)⟩
  split
  next he => exact Or.inl ⟨rfl,he.le⟩
  next he => exact Or.inr ⟨rfl,le_of_not_gt he⟩

theorem small_value (h : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ f x i)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ Icc a b, ‖f x‖ < ε := by
  classical
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (‖b-a‖ / δ)
  have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (by positivity) hn : (0:ℝ) < n)
  obtain ⟨x,hx,hy⟩ := mixed_cell (label_faces a b f hn')
  have hx' (j) := (hx j).le
  have hmem := location_mem h hn' hx'
  refine ⟨_,hmem,(pi_norm_lt_iff hε).mpr fun i => ?_⟩
  obtain ⟨y,hy,hd⟩ := hy i
  have hy' (j) : y j ≤ n := by
    have hh := (hy j).2
    simp only [Finset.mem_univ,ite_true] at hh
    exact hh.trans (hx j)
  have he := hclose _ hmem _ (location_mem h hn' hy') (close_location h hy hδ hn)
  rw [dist_eq_norm,pi_norm_lt_iff hε] at he
  have h₁ := he i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt] at h₁
  rw [Real.norm_eq_abs,abs_lt]
  rcases label_sign h hl hr hn' hx' i with ⟨ha,hx⟩ | ⟨ha,hx⟩ <;>
    rcases label_sign h hl hr hn' hy' i with ⟨hb,hy⟩ | ⟨hb,hy⟩
  · exact (hd (hb.trans ha.symm)).elim
  · constructor <;> linarith
  · constructor <;> linarith
  · exact (hd (hb.trans ha.symm)).elim

end Cubical

/-- Poincaré–Miranda with weak boundary signs. -/
theorem miranda_weak (h : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ f x i) :
    ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) hf.norm
  refine ⟨x,hx,?_⟩
  by_contra he
  obtain ⟨y,hy,hy'⟩ := Cubical.small_value h hf hl hr (norm_pos_iff.mpr he)
  exact hy'.not_ge (hm hy)

/-- Poincaré–Miranda with strict boundary signs. -/
theorem miranda (h : ∀ i, a i < b i) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i < 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 < f x i) :
    ∃ x ∈ Icc a b, f x = 0 :=
  miranda_weak (fun i => (h i).le) hf (fun x hx i he => (hl x hx i he).le)
    (fun x hx i he => (hr x hx i he).le)

/-- Brouwer fixed point theorem for a finite closed real box. -/
theorem brouwer_box (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : MapsTo f (Icc a b) (Icc a b)) :
    ∃ x ∈ Icc a b, f x = x := by
  have hc : ContinuousOn (fun x => x - f x) (Icc a b) := continuousOn_id.sub hf
  obtain ⟨x,hx,he⟩ := miranda_weak h hc
    (fun x hx i he => sub_nonpos.mpr (he.trans_le ((hm hx).1 i)))
    (fun x hx i he => sub_nonneg.mpr (((hm hx).2 i).trans he.ge))
  exact ⟨x,hx,(sub_eq_zero.mp he).symm⟩

end ProofAtlas.FPP
