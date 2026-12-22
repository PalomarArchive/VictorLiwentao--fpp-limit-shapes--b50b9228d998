module

public import ProofAtlas.FPP.Coin

/-! # Computing just the distinguished row and its polygonal error -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Pointwise
namespace ProofAtlas.FPP.Lattice
namespace Examples

open Rounding

def coinCounts (n : ℕ) : Counts n :=
  fun i => if 2 * value i = 1 ∨ 2 * value i = 1 + 1/1024 then
    ⟨n^8/2, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩ else 0

def coinPoints (n : ℕ) : Finset (ℚ × ℚ) := insert 0 (LowerSearch.certified (coinCounts n))

def singleWidth (k : ℕ) (c : Counts (k+1)) : ℚ :=
  Finset.univ.sup' (show (Finset.univ : Finset (Grid (k+1))).Nonempty from
    ⟨snap (k+1) eastDirection,Finset.mem_univ _⟩)
    (fun p => upperRat c p - LowerSearch.entry c p)

def singleError (k : ℕ) (c : Counts (k+1)) : ℚ :=
  2*1458 / ((k+1:ℕ) : ℚ) + singleWidth k c

theorem coinCounts_correct {n : ℕ} (hn : 0 < n) (hd : 2048 ∣ n) :
    coinCounts n = rowCounts coinRow n := by
  funext i
  apply Fin.ext
  have he := rowCounts_spec hn (coin_isRow hn hd) i
  rw [row_mass,coin_masses] at he
  have hv :
      (2 * value i = 1 ∨ 2 * value i = 1 + 1 / 1024) ↔
      2 * ((i.val : ℝ≥0) / n) = 1 ∨ 2 * ((i.val : ℝ≥0) / n) = 1 + ε := by
    unfold value ε
    rw [← Rat.cast_inj (α := ℝ),← Rat.cast_inj (α := ℝ),← NNReal.coe_inj,← NNReal.coe_inj]
    push_cast
    rfl
  unfold coinCounts
  simp only [hv]
  split_ifs at he ⊢ with h
  · have hm : (2:ℝ≥0) * (rowCounts coinRow n i).val = (n:ℝ≥0)^8 := by
      rw [div_eq_div_iff (by norm_num) (by positivity),one_mul] at he
      rw [mul_comm,he]
    have hnat : 2 * (rowCounts coinRow n i).val = n^8 := by exact_mod_cast hm
    change n^8 / 2 = _
    omega
  rw [eq_div_iff (by positivity), zero_mul] at he
  exact_mod_cast he

theorem coinCounts_mem {n : ℕ} (hn : 0 < n) (hd : 2048 ∣ n) :
    coinCounts n ∈ enumerate n := by
  rw [coinCounts_correct hn hd]
  exact rowCounts_mem hn (coin_isRow hn hd)

theorem coin_decode {n : ℕ} (hn : 0 < n) (hd : 2048 ∣ n) :
    decode hn ⟨coinCounts n,coinCounts_mem hn hd⟩ = coinRow := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [decode_measure]
  simp only [coinCounts_correct hn hd]
  exact atomic_rowCounts hn (coin_isRow hn hd)

theorem polygon_points {n : ℕ} (hn : 0 < n) (hd : 2048 ∣ n) :
    polygon coinRow n =
      convexHull ℝ ((fun q : ℚ × ℚ => ((q.1 : ℝ),(q.2 : ℝ))) '' (coinPoints n : Set (ℚ × ℚ))) := by
  have he (q : ℚ × ℚ) : q ∈ coinPoints n ↔ q = 0 ∨ q ∈ kept coinRow n := by
    have h := LowerSearch.certified_iff hn ⟨coinCounts n,coinCounts_mem hn hd⟩ q
    rw [coin_decode hn hd] at h
    rw [coinPoints,Finset.mem_insert,h]
    tauto
  rw [show (coinPoints n : Set (ℚ × ℚ)) = insert 0 (kept coinRow n) by
    ext q; exact he q, image_insert_eq]
  simp [polygon]
  rfl

theorem single_gap (k : ℕ) (c : {c // c ∈ enumerate (k+1)}) (x : Direction) :
    let ν := decode (Nat.succ_pos k) c
    upper ν x (k+1) - lower ν x (k+1) ≤ singleError k c.val := by
  intro ν
  let y := direction (Nat.succ_pos k) (snap (k+1) x)
  have hs : dist y.val x.val ≤ 1 / (↑(k+1:ℕ) : ℝ) := snap_error _ _
  have h : (upperRat c.val (snap (k+1) x) : ℝ) -
      LowerSearch.entry c.val (snap (k+1) x) ≤ singleWidth k c.val := by
    rw [← Rat.cast_sub,Rat.cast_le]
    exact Finset.le_sup' (fun p => upperRat c.val p - LowerSearch.entry c.val p)
      (Finset.mem_univ _)
  rw [upperRat_eq (Nat.succ_pos k) c,LowerSearch.entry_eq (Nat.succ_pos k) c] at h
  have hu := upper_sub_le ν x y (k+1)
  rw [dist_comm] at hu
  simp only [singleError,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith [lower_sub_le ν y x (k+1)]

theorem single_better (k : ℕ) (c : {c // c ∈ enumerate (k+1)}) :
    singleError k c.val ≤ errorRat k := by
  apply add_le_add le_rfl
  apply Finset.sup'_le
  intro p _
  exact Finset.le_sup' (fun z : Counts (k+1) × Grid (k+1) =>
      upperRat z.1 z.2 - LowerSearch.entry z.1 z.2)
    (show (c.val,p) ∈ measurements k from Finset.mem_product.mpr ⟨c.property,Finset.mem_univ _⟩)

theorem coin_single_error (k : ℕ) (hd : 2048 ∣ k+1) :
    d₁ (polarBody coinBody) ((2:ℝ) • polygon coinRow (k+1)) ≤
      2 * (singleError k (coinCounts (k+1)) : ℝ) := by
  let r := (singleError k (coinCounts (k+1)) : ℝ)
  have he (x : Direction) : upper coinRow x (k+1) - lower coinRow x (k+1) ≤ r := by
    have h := single_gap k ⟨coinCounts (k+1),coinCounts_mem (Nat.succ_pos k) hd⟩ x
    dsimp only at h
    rwa [coin_decode (Nat.succ_pos k) hd] at h
  have hr : 0 ≤ r := (gap_nonneg _ _ _).trans (he eastDirection)
  rw [coin_polar,d₁]
  let P := polygon coinRow (k+1)
  have hdist : hausdorffEDist (rotate '' ((2:ℝ) • timePolar coinRow)) (rotate '' ((2:ℝ) • P))
      ≤ ENNReal.ofReal (2*r) := by
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
      have hq' : ∀ x : Direction, ∃ p ∈ P, coord q x.val ≤ coord p x.val + r := by
        intro x
        obtain ⟨p,hp,heq⟩ := (polygon_support coinRow (k+1) x).1
        refine ⟨p,hp,?_⟩
        change coord p x.val = _ at heq
        linarith [hq x,he x,planeTime_le_upper coinRow x (k+1)]
      obtain ⟨p,hp,hpr⟩ := near_of_support (convex_convexHull ℝ _) (polygon_compact _ _) hr hq'
      refine ⟨_,⟨(2:ℝ) • p,smul_mem_smul_set hp,rfl⟩,?_⟩
      rw [edist_dist,map_smul,map_smul,dist_smul₀,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpr (by norm_num))
    · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have hp' : p ∈ timePolar coinRow := fun x =>
        ((polygon_support _ _ x).2 (mem_image_of_mem _ hp)).trans (lower_le_planeTime ..)
      exact ⟨_,⟨(2:ℝ) • p,smul_mem_smul_set hp',rfl⟩,by rw [edist_self]; exact bot_le⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Examples

end ProofAtlas.FPP.Lattice
