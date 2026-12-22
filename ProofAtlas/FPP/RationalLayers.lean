module

public import ProofAtlas.FPP.LayerFaces
public import ProofAtlas.FPP.BinCounts

/-!
# Explicit multiplicities for rational nested jumps

All signed input coordinates have denominator n. Dividing the times by
two puts the resulting law in the normalized rows of level 2n. This
calculation permits arbitrary signs at the endpoints and uses the
positive-part conventions of the continuous parameter map.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice.Layers
open Set MeasureTheory
open scoped NNReal ENNReal

namespace Mesh

variable {j n : ℕ}

abbrev Code (j : ℕ) := Slot j → ℤ

def cost (x : Code j) : ℕ := (x none).toNat + ∑ i, (x (odd i)).toNat

def number (n : ℕ) (x : Code j) (k : ℕ) : ℕ :=
  n + (x none).toNat + ∑ i, if (-x (even i)).toNat ≤ k then (x (odd i)).toNat else 0

def entry (n : ℕ) (x : Code j) (k : ℕ) : Rounding.Index (2*n) :=
  ⟨min (number n x k) ((2*n)^5), Nat.lt_succ_of_le (min_le_right _ _)⟩

def codeCounts (n : ℕ) (x : Code j) : Rounding.Counts (2*n) := Bins.counts n (entry n x)

noncomputable section

def input (n : ℕ) (x : Code j) : Input j := fun i => x i / (n:ℝ)

def dataLaw (n : ℕ) (x : Code j) : AdmissibleLaw :=
  law (base (input n x)) (size (input n x)) (prob (input n x))

theorem cost_mono : Monotone (cost (j:=j)) := by
  intro x y h
  exact Nat.add_le_add (Int.toNat_le_toNat (h _))
    (Finset.sum_le_sum fun _ _ => Int.toNat_le_toNat (h _))

theorem entry_num (_hn : 0 < n) {x : Code j} (hx : cost x ≤ n) (k : ℕ) :
    (entry n x k).val = number n x k := by
  have h : number n x k ≤ n + cost x := by
    unfold number cost
    rw [add_assoc]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum fun _ _ => by split <;> omega
  have h' : 2*n ≤ (2*n)^5 := Nat.le_self_pow (by decide) _
  exact min_eq_left (by omega)

theorem positivePart (n : ℕ) (x : ℤ) :
    ((Real.toNNReal ((x:ℝ) / (n:ℝ)) : ℝ≥0):ℝ) = (x.toNat:ℝ) / n := by
  rcases le_total 0 x with h|h
  · rw [Real.coe_toNNReal _ (by positivity),← Int.cast_natCast x.toNat,Int.toNat_of_nonneg h]
  rw [Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast h) (by positivity)),Int.toNat_eq_zero.mpr h]
  simp

theorem cap_eq (n : ℕ) (x : Code j) :
    (cap (base (input n x)) (size (input n x)) : ℝ) = 1 + (cost x:ℝ) / n := by
  simp only [cap,base,input,size,cost,NNReal.coe_add,NNReal.coe_sum,NNReal.coe_one,
    positivePart,← Finset.sum_div,Nat.cast_add,Nat.cast_sum,add_assoc,add_div]

theorem cap_le_two (_hn : 0 < n) {x : Code j} (hx : cost x ≤ n) :
    cap (base (input n x)) (size (input n x)) ≤ 2 := by
  rw [← NNReal.coe_le_coe,cap_eq,NNReal.coe_ofNat]
  linarith [div_le_one_of_le₀ (Nat.cast_le (α:=ℝ) |>.mpr hx) (Nat.cast_nonneg n)]

theorem jump_eq (hn : 0 < n) (x : Code j) {k : ℕ} {r : ℝ} (hr : r ∈ Bins.part n k)
    (i : Fin j) :
    (jump (size (input n x) i) (prob (input n x) i) r : ℝ) =
      ((if (-x (even i)).toNat ≤ k then (x (odd i)).toNat else 0 : ℕ) : ℝ) / n := by
  have h : ((prob (input n x) i):ℝ) < r ↔ (-x (even i)).toNat ≤ k := by
    rw [prob,input,← neg_div,← Int.cast_neg,positivePart]
    constructor
    · intro he
      have hh := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (he.trans_le hr.2)
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
    intro he
    exact (div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)).trans_lt hr.1
  unfold jump
  simp only [h]
  split
  · exact positivePart _ _
  · simp

theorem atom_eq (hn : 0 < n) {x : Code j} (hx : cost x ≤ n)
    {k : ℕ} {r : ℝ} (hr : r ∈ Bins.part n k) :
    2⁻¹ * value (base (input n x)) (size (input n x)) (prob (input n x)) r =
      Rounding.atom (entry n x k) := by
  apply NNReal.eq
  simp only [Rounding.atom,entry_num hn hx,value,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,
    NNReal.coe_add,NNReal.coe_sum,NNReal.coe_one,NNReal.coe_div,NNReal.coe_natCast,
    jump_eq hn x hr,← Finset.sum_div]
  rw [base,input,positivePart,number]
  push_cast
  field_simp

theorem atomic_eq (hn : 0 < n) {x : Code j} (hx : cost x ≤ n) :
    Rounding.atomic (codeCounts n x) = (scale (dataLaw n x).val 2⁻¹).toMeasure := by
  let Y := value (base (input n x)) (size (input n x)) (prob (input n x))
  have hY : Measurable Y := measurable_value _ _ _
  have hμ : (dataLaw n x).val.toMeasure = Rounding.uniform.map Y := rfl
  have hf : Measurable (fun t : ℝ≥0 => 2⁻¹ * t) := by fun_prop
  rw [← (scale_law _ _).map_eq,hμ,Measure.map_map hf hY]
  exact Bins.atomic_map hn _ (hf.comp hY) fun _ _ _ hr => atom_eq hn hx hr

theorem counts_mem (hn : 0 < n) {x : Code j} (hx : cost x ≤ n) :
    codeCounts n x ∈ Rounding.enumerate (2*n) := by
  apply Bins.mem_of_atomic (by omega) (atomic_eq hn hx)
  have hb : ∀ᵐ t ∂(dataLaw n x).val.toMeasure, t ≤ 2 :=
    (law_mem _ _ _).mono fun _ h => h.2.trans (cap_le_two hn hx)
  rw [← (scale_law _ _).map_eq, ae_map_iff (scale_law (dataLaw n x).val 2⁻¹).measurable.aemeasurable
    measurableSet_Iic]
  exact hb.mono fun t ht => (inv_mul_le_iff₀ (by norm_num : (0:ℝ≥0) < 2)).mpr
    (by simpa using ht)

theorem data_scaled (hn : 0 < n) {x : Code j} (hx : cost x ≤ n) (u : Plane) :
    lawTime (dataLaw n x) u = 2 * planeTime
      (Rounding.decode (by omega) ⟨codeCounts n x,counts_mem hn hx⟩) u := by
  let c := (⟨codeCounts n x,counts_mem hn hx⟩ : {c // c ∈ Rounding.enumerate (2*n)})
  let ρ := Rounding.decode (by omega) c
  have he : ρ.val = scale (dataLaw n x).val 2⁻¹ := ProbabilityMeasure.toMeasure_injective
    ((Rounding.decode_measure _ c).trans (atomic_eq hn hx))
  have hd := lawTime_scaled (dataLaw n x) ρ (by norm_num : (0:ℝ≥0) < 2)
    (by rw [he,scale_scale,mul_inv_cancel₀ (by norm_num),scale_one]) u
  simpa only [NNReal.coe_ofNat] using hd

end
end Mesh
end ProofAtlas.FPP.Lattice.Layers
