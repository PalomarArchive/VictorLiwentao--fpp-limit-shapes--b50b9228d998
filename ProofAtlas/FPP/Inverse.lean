module

public import ProofAtlas.FPP.Response
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous inversion of concave perturbations of the identity

For arbitrary index sets, bounds on a larger cube control slopes on
the smaller cube. Geometric residual decay and product compactness
suffice for existence and continuity of the simultaneous inverse.
-/

@[expose] public section

open Set Filter Topology
namespace ProofAtlas.FPP.Interpolation

noncomputable section

def cube (ι : Type) : Set (ι → ℝ) := Icc (fun _ => 1) (fun _ => 2)
def enlargedCube (ι : Type) : Set (ι → ℝ) := Icc (fun _ => 1/2) (fun _ => 3)
def targetCube (ι : Type) : Set (ι → ℝ) := Icc (fun _ => 5/4) (fun _ => 7/4)

variable {ι : Type}

theorem cube_le : cube ι ⊆ enlargedCube ι :=
  Icc_subset_Icc (fun _ => by norm_num) (fun _ => by norm_num)

theorem cube_bound {b c : ι → ℝ} (hb : b ∈ cube ι) (hc : c ∈ cube ι) (i : ι) :
    |b i - c i| ≤ 1 := by
  have h := And.intro (hb.1 i) (hb.2 i)
  have k := And.intro (hc.1 i) (hc.2 i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem chord_upper {E : (ι → ℝ) → ℝ}
    (hE : ConcaveOn ℝ (enlargedCube ι) E)
    (hB : ∀ a ∈ enlargedCube ι, |E a| ≤ 1/64)
    {b c : ι → ℝ} (hb : b ∈ cube ι) (hc : c ∈ cube ι)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ i, |b i - c i| ≤ δ) :
    E c - E b ≤ 1/16 * δ := by
  let u := fun i => b i + (b i - c i)/(2*δ)
  have hu (i : ι) : |(b i - c i)/(2*δ)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*δ), div_le_iff₀ (by positivity)]
    linarith [h i]
  have hu' : u ∈ enlargedCube ι := by
    constructor
    · intro i
      change 1/2 ≤ b i + (b i - c i)/(2*δ)
      linarith [(abs_le.mp (hu i)).1, hb.1 i]
    · intro i
      change b i + (b i - c i)/(2*δ) ≤ 3
      linarith [(abs_le.mp (hu i)).2, hb.2 i]
  have ha : 0 < 1+2*δ := by positivity
  have hsum : 1/(1+2*δ) + (2*δ)/(1+2*δ) = 1 := by rw [← add_div, div_self ha.ne']
  have he : (1/(1+2*δ)) • c + ((2*δ)/(1+2*δ)) • u = b := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    field_simp
    ring
  have hconc := hE.2 (cube_le hc) hu' (by positivity) (by positivity) hsum
  rw [he, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, div_le_iff₀ ha] at hconc
  nlinarith [(abs_le.mp (hB b (cube_le hb))).2, (abs_le.mp (hB u hu')).1]

/-- Equation (7.3) coordinate by coordinate, without choosing a sup metric
topology on the product. -/
theorem chord_bound {E : (ι → ℝ) → ℝ}
    (hE : ConcaveOn ℝ (enlargedCube ι) E)
    (hB : ∀ a ∈ enlargedCube ι, |E a| ≤ 1/64)
    {b c : ι → ℝ} (hb : b ∈ cube ι) (hc : c ∈ cube ι)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |b i - c i| ≤ δ) :
    |E b - E c| ≤ 1/16 * δ := by
  rcases hδ.eq_or_lt with rfl | hd
  · have he : b = c := funext fun i => sub_eq_zero.mp (abs_nonpos_iff.mp (h i))
    simp [he]
  · exact abs_sub_le_iff.mpr ⟨chord_upper hE hB hc hb hd
      (fun i => by rw [abs_sub_comm]; exact h i), chord_upper hE hB hb hc hd h⟩

variable {H : (ι → ℝ) → ι → ℝ}

def residual (H : (ι → ℝ) → ι → ℝ) (i : ι) (b : ι → ℝ) := H b i - b i

/-- Hypotheses obtained from the bounds on the enlarged parameter cube. -/
structure NearIdentity (H : (ι → ℝ) → ι → ℝ) : Prop where
  concave : ∀ i, ConcaveOn ℝ (enlargedCube ι) (fun b => H b i)
  close : ∀ b ∈ enlargedCube ι, ∀ i, |H b i - b i| ≤ 1/64
  cont : ContinuousOn H (cube ι)

theorem NearIdentity.contract (hH : NearIdentity H)
    {b c : ι → ℝ} (hb : b ∈ cube ι) (hc : c ∈ cube ι)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |b i - c i| ≤ δ) (i : ι) :
    |residual H i b - residual H i c| ≤ 1/16 * δ := by
  have he : ConcaveOn ℝ (enlargedCube ι) (residual H i) :=
    (hH.concave i).sub ((LinearMap.proj i).convexOn (hH.concave i).1)
  exact chord_bound he (fun a ha => hH.close a ha i) hb hc hδ h

private theorem small_all {x : ℝ} (h : ∀ n : ℕ, |x| ≤ (1/16 : ℝ)^n) : x = 0 :=
  abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) h)

theorem NearIdentity.injective (hH : NearIdentity H) :
    Function.Injective ((cube ι).domRestrict H) := by
  intro b c he
  have hs : ∀ n : ℕ, ∀ i, |b.val i - c.val i| ≤ (1/16 : ℝ)^n := by
    intro n
    induction n with
    | zero => simpa using (cube_bound b.property c.property)
    | succ n ih =>
      intro i
      have hi := hH.contract b.property c.property (by positivity) ih i
      have he' : H b.val i = H c.val i := congrFun he i
      rw [pow_succ', ← neg_sub, abs_neg]
      rw [residual, residual, he', sub_sub_sub_cancel_left] at hi
      exact hi
  exact Subtype.ext (funext fun i => sub_eq_zero.mp (small_all (fun n => hs n i)))

theorem NearIdentity.solve (hH : NearIdentity H) (z : targetCube ι) :
    ∃ b : cube ι, H b.val = z.val := by
  let : CompactSpace (cube ι) := isCompact_iff_compactSpace.mp isCompact_Icc
  let T (n : ℕ) := {b : cube ι | ∀ i, |H b.val i - z.val i| ≤ (1/16 : ℝ)^n}
  have hcl (n : ℕ) : IsClosed (T n) := by
    rw [show T n = ⋂ i, {b : cube ι | |H b.val i - z.val i| ≤ (1/16 : ℝ)^n} by
      ext; simp [T]]
    exact isClosed_iInter fun i => isClosed_le
      (((continuous_apply i).comp hH.cont.domRestrict).sub continuous_const).abs continuous_const
  have hdec (n : ℕ) : T (n+1) ⊆ T n := by
    intro b hb i
    refine (hb i).trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hne (n : ℕ) : (T n).Nonempty := by
    induction n with
    | zero =>
      let b : cube ι := ⟨fun _ => 1, le_rfl, fun _ => by norm_num⟩
      refine ⟨b, fun i => ?_⟩
      have h := abs_le.mp (hH.close b.val (cube_le b.property) i)
      have hb : b.val i = 1 := rfl
      rw [pow_zero, abs_le]
      constructor <;> linarith [z.property.1 i, z.property.2 i]
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      let a := fun i => z.val i - residual H i b.val
      have ha : a ∈ cube ι := by
        constructor <;> intro i <;>
          have h := abs_le.mp (hH.close b.val (cube_le b.property) i) <;>
          simp only [a, residual] <;> linarith [z.property.1 i, z.property.2 i]
      have hab (i : ι) : |a i - b.val i| ≤ (1/16 : ℝ)^n := by
        rw [show a i - b.val i = z.val i - H b.val i by unfold a residual; ring, abs_sub_comm]
        exact hb i
      refine ⟨⟨a,ha⟩,fun i => ?_⟩
      change |H a i - z.val i| ≤ _
      rw [show H a i - z.val i = residual H i a - residual H i b.val by
        simp only [residual, a]; ring, pow_succ']
      exact hH.contract ha b.property (by positivity) hab i
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hdec hne (hcl 0).isCompact hcl
  exact ⟨b,funext fun i => sub_eq_zero.mp (small_all fun n => mem_iInter.mp hb n i)⟩

/-- The simultaneous inverse is unique at every point and continuous in
the product topology, even for an infinite set of prescribed data. -/
theorem NearIdentity.inverse (hH : NearIdentity H) :
    ∃ g : targetCube ι → cube ι, Continuous g ∧
      ∀ z : targetCube ι, H (g z).val = z.val ∧ ∀ b : cube ι, H b.val = z.val → b = g z := by
  let : CompactSpace (cube ι) := isCompact_iff_compactSpace.mp isCompact_Icc
  choose g hg using hH.solve
  refine ⟨g, ?_, fun z => ⟨hg z, fun b hb => hH.injective (hb.trans (hg z).symm)⟩⟩
  rw [(hH.cont.domRestrict.isClosedEmbedding hH.injective).isEmbedding.continuous_iff]
  have he : (cube ι).domRestrict H ∘ g = Subtype.val := funext hg
  rw [he]
  exact continuous_subtype_val

end
end ProofAtlas.FPP.Interpolation
