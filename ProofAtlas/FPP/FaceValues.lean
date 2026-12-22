module

public import ProofAtlas.FPP.RationalLayers
public import ProofAtlas.FPP.BoxCertificate

/-!
# A finite rational certificate for a common interpolation box

Evaluate two opposite vertices per coordinate with rigorous table errors.
Take the middle third of every resulting gap as the output. Because the
continuous parameter map is monotone, the certificate suffices on every
face and leaves room for smoothing.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice.Layers.Mesh
open Set MeasureTheory Function
open scoped NNReal ENNReal

variable {j n : ℕ}

abbrev QData (j : ℕ) := Slot j → ℚ

def sector (s : ℚ) : ℚ × ℚ := (1,(1-s)/(1+s))

def estimate (n : ℕ) (x : Code j) (s : ℚ) : ℚ :=
  (1+s) * rationalEval (codeCounts n x) (sector s)

def tol (n : ℕ) : ℚ := 2 * errorRat (2*n-1)

/-- Maximum on the face of low input, including the table error. -/
def low (n : ℕ) (S : QData j) (a b : Code j) (i : Slot j) : ℚ :=
  estimate n (update b i (a i)) (S i) + tol n

/-- Minimum on the face of high input, including the table error. -/
def high (n : ℕ) (S : QData j) (a b : Code j) (i : Slot j) : ℚ :=
  estimate n (update a i (b i)) (S i) - tol n

def lowerEnd (n : ℕ) (S : QData j) (a b : Code j) (i : Slot j) : ℚ :=
  (2 * low n S a b i + high n S a b i) / 3

def upperEnd (n : ℕ) (S : QData j) (a b : Code j) (i : Slot j) : ℚ :=
  (low n S a b i + 2 * high n S a b i) / 3

def pass (n : ℕ) (S : QData j) (a b : Code j) (ε : ℚ) : Bool :=
  decide (0 < n ∧ (∀ i, S i ∈ Icc (0:ℚ) 1) ∧ (∀ i, a i < b i) ∧ cost b ≤ n ∧
    (cost b:ℚ) / n < ε ∧ ∀ i, low n S a b i < high n S a b i)

noncomputable section

def realData (S : QData j) : Slot j → ℝ := fun i => S i

theorem sector_unit {s : ℚ} (hs : s ∈ Icc (0:ℚ) 1) :
    max |(sector s).1| |(sector s).2| = 1 := by
  have hp := hs.1
  have hn : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  simp only [sector,abs_one,abs_of_nonneg (div_nonneg hn (by positivity : 0 ≤ 1+s))]
  exact max_eq_left ((div_le_one (by positivity)).mpr (by linarith))

theorem sector_point {s : ℚ} (hs : s ∈ Icc (0:ℚ) 1) :
    diamondPoint s = ((1+(s:ℝ))/2) • (((sector s).1:ℝ),((sector s).2:ℝ)) := by
  have hp : 0 ≤ (s:ℝ) := Rat.cast_nonneg.mpr hs.1
  ext <;> simp [diamondPoint,sector]
  field_simp

theorem estimate_error (hn : 0 < n) {x : Code j} (hx : cost x ≤ n)
    {S : QData j} (i : Slot j) (hs : S i ∈ Icc (0:ℚ) 1) :
    |(estimate n x (S i):ℝ) - samples (realData S) (input n x) i| ≤ tol n := by
  let c := (⟨codeCounts n x,counts_mem hn hx⟩ : {c // c ∈ Rounding.enumerate (2*n)})
  let ρ := Rounding.decode (by omega) c
  have hp : 0 ≤ (S i:ℝ) := Rat.cast_nonneg.mpr hs.1
  have hp' : (S i:ℝ) ≤ 1 := by exact_mod_cast hs.2
  have hu := rationalEval_error (by omega) c (sector_unit hs)
  change |(estimate n x (S i):ℝ) - lawTime (dataLaw n x) (diamondPoint (S i))| ≤ _
  rw [estimate,tol,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,
    data_scaled hn hx,sector_point hs,planeTime_smul,abs_of_nonneg (by positivity :
      0 ≤ (1+(S i:ℝ))/2),← mul_assoc, mul_div_cancel₀ _ (by norm_num),
    ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+(S i:ℝ))]
  exact mul_le_mul (by linarith) hu (abs_nonneg _) (by norm_num)

theorem input_update (n : ℕ) (x y : Code j) (i : Slot j) :
    input n (update x i (y i)) = update (input n x) i (input n y i) := by
  ext r
  by_cases h : r = i
  · subst r; simp [input]
  · simp [input,h]

theorem update_bound {a b : Code j} (ha : ∀ i, a i < b i) (hc : cost b ≤ n) (i : Slot j) :
    cost (update b i (a i)) ≤ n ∧ cost (update a i (b i)) ≤ n := by
  constructor
  · refine (cost_mono ?_).trans hc
    intro r
    by_cases h : r = i
    · subst r; simpa using (ha i).le
    · simp [h]
  · refine (cost_mono ?_).trans hc
    intro r
    by_cases h : r = i
    · subst r; simp
    · simpa [h] using (ha r).le

theorem pass_sound {S : QData j} {a b : Code j} {ε : ℚ} (hε : 0 < ε)
    (h : pass n S a b ε) :
    let A := realData (lowerEnd n S a b)
    let B := realData (upperEnd n S a b)
    let E := (ε:ℝ).toNNReal
    (∀ i, A i < B i) ∧ ∀ y ∈ Icc A B,
    (∃ ν : AdmissibleLaw, FewAtoms ν.val (j+1) ∧
      (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 (1+E)) ∧
      ∀ i, lawTime ν (diamondPoint (S i)) = y i) ∧
    (∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+E) ∧
      ∀ i, lawTime ν (diamondPoint (S i)) = y i) := by
  rw [pass,decide_eq_true_eq] at h
  obtain ⟨hn,hs,ha,hc,hr,hg⟩ := h
  have hab (i) : input n a i < input n b i :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr (ha i)) (by positivity)
  have hh : cap (base (input n b)) (size (input n b)) < 1 + (ε:ℝ).toNNReal := by
    rw [← NNReal.coe_lt_coe,cap_eq,NNReal.coe_add,NNReal.coe_one,
      Real.coe_toNNReal _ (Rat.cast_pos.mpr hε).le,add_lt_add_iff_left]
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_lt (K:=ℝ)).mpr hr
  have hAB (i) : realData (lowerEnd n S a b) i < realData (upperEnd n S a b) i :=
    Rat.cast_lt.mpr (by unfold lowerEnd upperEnd; linarith [hg i])
  refine ⟨hAB,realize_vertices (S:=realData S) hab (cap_le_two hn hc) hh hAB ?_ ?_⟩
  · intro i
    have he := (abs_le.mp (estimate_error hn (update_bound ha hc i).1 i (hs i))).1
    rw [input_update] at he
    have h' : (low n S a b i:ℝ) < realData (lowerEnd n S a b) i :=
      Rat.cast_lt.mpr (by unfold lowerEnd; linarith [hg i])
    rw [low,Rat.cast_add] at h'
    linarith
  intro i
  have he := (abs_le.mp (estimate_error hn (update_bound ha hc i).2 i (hs i))).2
  rw [input_update] at he
  have h' : realData (upperEnd n S a b) i < (high n S a b i:ℝ) :=
    Rat.cast_lt.mpr (by unfold upperEnd; linarith [hg i])
  rw [high,Rat.cast_sub] at h'
  linarith

end
end ProofAtlas.FPP.Lattice.Layers.Mesh
