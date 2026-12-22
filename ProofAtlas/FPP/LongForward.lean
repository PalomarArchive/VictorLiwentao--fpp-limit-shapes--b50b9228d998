module

public import ProofAtlas.FPP.RightUpper
public import ProofAtlas.FPP.Thresholds

/-! # Contact forced by unbounded directed paths from a bounded set -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace Oriented

/-- For arbitrarily late times there is a path at the specified speed.
The starting point may depend on the requested time. -/
def longForward (k : ℕ) (a : ℝ) : Set Environment :=
  {w | ∀ R : ℕ, ∃ x y : Vertex, |x.1| ≤ k ∧ time x = 0 ∧ (R : ℤ) ≤ time y ∧
    a * (time y : ℝ) ≤ 2 * (y.1 : ℝ) - time y ∧ 0 ≤ y.2 ∧ Reach w x y}

theorem longForward_measurable (k : ℕ) (a : ℝ) : MeasurableSet (longForward k a) := by
  let P (R : ℕ) (x y : Vertex) := |x.1| ≤ k ∧ time x = 0 ∧ (R : ℤ) ≤ time y ∧
    a * (time y : ℝ) ≤ 2 * (y.1 : ℝ) - time y ∧ 0 ≤ y.2
  rw [show longForward k a = ⋂ R, ⋃ x, ⋃ y, ⋃ _ : P R x y, {w | Reach w x y} by
    ext w; simp only [longForward,P,mem_ofPred_eq,mem_iInter,mem_iUnion,exists_prop,and_assoc]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ reach_measurable ..

theorem longForward_upper (ν : AdmissibleLaw) {k : ℕ} {a : ℝ} {w : Environment}
    (ha : 0 ≤ a) (h : UniformError (lawTime ν) w) (hp : w ∈ longForward k a) :
    lawTime ν (diamondPoint a) ≤ 1 := by
  by_contra! hg
  let ε := (lawTime ν (diamondPoint a) - 1) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨D,hD,hD'⟩ := h.affine hε
  let J := Icc (-(k:ℤ)) k
  have hJ : J.Finite := finite_Icc _ _
  obtain ⟨C,hC⟩ := ((hJ.prod hJ).image (fun x ↦ travel x w)).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_gt (max 0 ((C+D)/ε))
  obtain ⟨x,y,hx,hxt,hy,hfast,hy₂,hr⟩ := hp R
  have hxb : travel x w ≤ C := by
    apply hC
    refine ⟨x,?_,rfl⟩
    simp only [J,mem_prod,mem_Icc]
    unfold time at hxt
    have hxx := abs_le.mp hx
    omega
  have hy' : (R : ℝ) ≤ time y := by exact_mod_cast hy
  have ht : 0 < (time y : ℝ) := lt_of_lt_of_le ((le_max_left _ _).trans_lt hR) hy'
  have hd : C + D < (time y : ℝ) * ε := (div_lt_iff₀ hε).mp
    (lt_of_lt_of_le ((le_max_right _ _).trans_lt hR) hy')
  have ht' : (y.1 : ℝ) + y.2 = time y := by simp [time]
  have h₁ : (0 : ℝ) ≤ y.1 := by linarith [mul_nonneg ha ht.le]
  have hrad : (radius y : ℝ) ≤ time y := by
    have hn : 0 ≤ y.1 := by exact_mod_cast h₁
    exact_mod_cast (show (radius y : ℤ) ≤ time y by unfold radius time; omega)
  let s := (2 * (y.1 : ℝ) - time y) / time y
  have hs : a ≤ s := (le_div_iff₀ ht).mpr hfast
  have he : point y = (time y : ℝ) • diamondPoint s := by
    ext <;> simp [point,diamondPoint,s] <;> field_simp <;> linarith only [ht']
  have hl : (time y : ℝ) * lawTime ν (diamondPoint a) ≤ lawTime ν (point y) := by
    rw [he, lawTime_smul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (lawTime_diamond_mono ν ha hs) ht.le
  have hu := (abs_le.mp (hD' y)).1
  have hc := hr.travel_le
  rw [hxt, Int.cast_zero, sub_zero] at hc
  have he' : lawTime ν (diamondPoint a) = 1 + 2*ε := by unfold ε; ring
  rw [he'] at hl
  linarith only [hd,hl,hu,hc,hxb,mul_le_mul_of_nonneg_left hrad hε.le]

theorem contact_of_longForward (p : ℝ≥0) {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : 0 < field (twoPoint p).val (longForward k a)) :
    lawTime (twoPoint p) (diamondPoint a) = 1 := by
  refine le_antisymm ?_ (one_le_twoPoint p ⟨ha,ha'⟩)
  by_contra! hg
  apply h.ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [normalized_limit.ae_lawTime (twoPoint p)] with w hw
  exact fun hp ↦ hg.not_ge (longForward_upper _ ha hw hp)

end Oriented

end ProofAtlas.FPP.Lattice
