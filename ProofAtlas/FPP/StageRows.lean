module

public import ProofAtlas.FPP.StageMeasure
public import ProofAtlas.FPP.RationalEval

/-!
# Recognizing and evaluating rational stages among the normalized rows
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Exclusion
open Interpolation Rounding

variable {P : Code} {u x : ℚ} {n : ℕ}

def OnMesh (P : Code) (n : ℕ) : Prop :=
  ∀ x ∈ vals P, ∃ i : Index n, value i = x/2

instance (P : Code) (n : ℕ) : Decidable (OnMesh P n) := by unfold OnMesh; infer_instance

def Represents (P : Code) (c : Counts n) : Prop :=
  OnMesh P n ∧ ∀ i : Index n, weight c i = mass P 1 (2*value i)

instance (P : Code) (c : Counts n) : Decidable (Represents P c) := by
  unfold Represents; infer_instance

theorem mass_outside (hx : x ∉ vals P) (u : ℚ) : mass P u x = 0 := by
  induction P generalizing u with
  | nil => simpa [mass] using (show (if 1=x then u else 0) = 0 by
      simp only [vals,Finset.mem_singleton] at hx
      simp [Ne.symm hx])
  | cons a P ih =>
    rcases a with ⟨r,y⟩
    simp only [vals,Finset.mem_insert,not_or] at hx
    simp [mass,Ne.symm hx.1,ih hx.2]

theorem nat_fraction {y : ℚ} (hy : 0 ≤ y) (hn : 0 < n) (hd : y.den ∣ n) :
    ∃ m : ℕ, y = (m:ℚ)/n := by
  obtain ⟨d,hd⟩ := hd
  refine ⟨y.num.natAbs*d,?_⟩
  have hden : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
  have hd' : (d:ℚ) ≠ 0 := by
    have : d ≠ 0 := fun hz => by simp [hz] at hd; omega
    exact_mod_cast this
  rw [hd,Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hy),
    mul_div_mul_right _ _ hd']
  exact (Rat.num_div_den y).symm

theorem onMesh_of_dvd (h : valid P 1) (hn : 0 < n)
    (hd : ∀ x ∈ vals P, (x/2).den ∣ n) : OnMesh P n := by
  intro x hx
  obtain ⟨hl,hu⟩ := vals_bound h hx
  obtain ⟨i,hi⟩ := nat_fraction (by linarith : 0 ≤ x/2) hn (hd x hx)
  have hle : i ≤ n := by
    have : (i:ℚ) / n ≤ 1 := by linarith
    exact_mod_cast (div_le_one (by positivity : 0 < (n:ℚ))).mp this
  exact ⟨⟨i,Nat.lt_succ_of_le (hle.trans (Nat.le_self_pow (by decide) _))⟩,hi.symm⟩

theorem mesh_full (h : valid P 1) (hm : OnMesh P n) :
    (halfLaw h).val.toMeasure (mesh n) = 1 := by
  rw [← prob_compl_eq_zero_iff (mesh_measurable _)]
  apply ae_iff.mp
  change ∀ᵐ t ∂(scale (edgeLaw (X P)).val 2⁻¹).toMeasure, t ∈ mesh n
  rw [← (scale_law _ _).map_eq,
    ae_map_iff (p := fun z => z ∈ mesh n) (scale_law (edgeLaw (X P)).val 2⁻¹).measurable.aemeasurable (mesh_measurable _),
    ← (X_bounded h).law.map_eq,
    ae_map_iff (p := fun z : ℝ≥0 => 2⁻¹*z ∈ mesh n) (X_measurable _).real_toNNReal.aemeasurable
      ((scale_law (edgeLaw (X P)).val 2⁻¹).measurable (mesh_measurable _))]
  refine ae_of_all _ fun t => ?_
  obtain ⟨x,hx,he⟩ := X_mem P t
  obtain ⟨i,hi⟩ := hm x hx
  convert atom_mem i using 1
  apply NNReal.coe_injective
  rw [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,
    Real.coe_toNNReal _ ((X_bounded h).nonneg _),he]
  have hi' : ((i.val:ℝ)/n) = (x:ℝ)/2 := by
    simpa [value] using congrArg (fun q : ℚ => (q:ℝ)) hi
  rw [atom,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,hi',div_eq_mul_inv,mul_comm]

theorem mass_grid (h : valid P 1) (i : Index n) :
    (((halfLaw h).val {atom i}) : ℝ) = (mass P 1 (2*value i):ℝ) :=
  half_mass h (by simp [atom,value])

theorem represents_rowCounts (h : valid P 1) (hn : 0 < n) (hm : OnMesh P n)
    (hr : IsRow n (halfLaw h)) : Represents P (rowCounts (halfLaw h) n) := by
  refine ⟨hm,fun i => Rat.cast_injective (α := ℝ) ?_⟩
  rw [← mass_grid h i,atom,rowCounts_spec hn hr]
  simp [weight]

theorem realize (h : valid P 1) (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ ∃ c ∈ enumerate n, Represents P c := by
  let D := ∏ x ∈ vals P, (x/2).den * (mass P 1 x).den
  have hD : 0 < D := Finset.prod_pos (fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))
  let n := D * (N+1)
  have hn : 0 < n := by unfold n; positivity
  have hd (x : ℚ) (hx : x ∈ vals P) : (x/2).den * (mass P 1 x).den ∣ n :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hx) _
  have hm := onMesh_of_dvd h hn fun x hx => dvd_trans (dvd_mul_right _ _) (hd x hx)
  have hr : IsRow n (halfLaw h) := by
    refine ⟨mesh_full h hm,fun i hi => ?_⟩
    let j : Index n := ⟨i,Nat.lt_succ_of_le hi⟩
    let x := 2*value j
    have hh : ((halfLaw h).val {(i:ℝ≥0)/n} : ℝ) = (mass P 1 x:ℝ) := mass_grid h j
    have hd' : (mass P 1 x).den ∣ n^8 := by
      by_cases hx : x ∈ vals P
      · exact dvd_trans (dvd_trans (dvd_mul_left _ _) (hd _ hx)) (dvd_pow_self _ (by decide))
      simp [mass_outside hx]
    have hpos : (0:ℚ) ≤ mass P 1 x := by
      have hh' : (0:ℝ) ≤ mass P 1 x := hh ▸ NNReal.coe_nonneg _
      exact_mod_cast hh'
    obtain ⟨m,he⟩ := nat_fraction hpos (by positivity : 0 < n^8) hd'
    refine ⟨m,NNReal.coe_injective ?_⟩
    rw [hh,he]
    simp
  have hn' : N ≤ n := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hD)
  exact ⟨n,hn',hn,_,rowCounts_mem hn hr,represents_rowCounts h hn hm hr⟩

theorem decode_represents (h : valid P 1) (hn : 0 < n) (c : {c // c ∈ enumerate n})
    (hc : Represents P c.val) : decode hn c = halfLaw h := by
  have he (i : Index n) :
      (halfLaw h).val {(i.val:ℝ≥0)/n} = ((c.val i).val:ℝ≥0)/(n:ℝ≥0)^8 := by
    apply NNReal.coe_injective
    rw [show (i.val:ℝ≥0)/n = atom i from rfl,mass_grid h,← hc.2]
    simp [weight]
  have hr : IsRow n (halfLaw h) :=
    ⟨mesh_full h hc.1,fun i hi => ⟨_,he ⟨i,Nat.lt_succ_of_le hi⟩⟩⟩
  have eq : rowCounts (halfLaw h) n = c.val := by
    funext i
    have hd := (rowCounts_spec hn hr i).symm.trans (he i)
    rw [div_left_inj' (by positivity : (n:ℝ≥0)^8 ≠ 0)] at hd
    exact Fin.ext (Nat.cast_injective hd)
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [decode_measure,← eq,atomic_rowCounts hn hr]

theorem represents_error (h : valid P 1) (hn : 0 < n) (c : {c // c ∈ enumerate n})
    (hc : Represents P c.val) {v : ℚ × ℚ} (hv : max |v.1| |v.2| = 1) :
    |(↑(2*rationalEval c.val v:ℚ):ℝ) - lawTime (edgeLaw (X P)) ((v.1:ℝ),(v.2:ℝ))| ≤
      2*(errorRat (n-1):ℝ) := by
  rw [half_time h,← decode_represents h hn c hc,Rat.cast_mul,Rat.cast_ofNat,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (rationalEval_error hn c hv) (by norm_num)

end ProofAtlas.FPP.Exclusion
