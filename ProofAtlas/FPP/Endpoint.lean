module

public import ProofAtlas.FPP.Peierls
public import ProofAtlas.FPP.LongForward
public import ProofAtlas.FPP.CellIndependence

/-!
# Contact near the horizontal axis (§6.2)

Use a deterministic coarse embedding. Both outgoing paths share their
first m−1 east steps. The whole test for a *site* involves m+1 bonds.
Distinct coarse sites use disjoint sets of bonds, even when incoming and
outgoing paths touch at their endpoints.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Oriented

def signalBond (u : Contour.Signal) : Bond := s(u.1,u.1+Contour.move u.2)

theorem signalBond_injective : Function.Injective signalBond := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    cases b <;> cases c <;> simp [Contour.move,Prod.ext_iff] at h₁ h₂ ⊢ <;> omega

theorem twoPoint_mass_one {p : ℝ≥0} (hp : p ≤ 1) :
    (twoPoint p).val.toMeasure {1} = p := by
  rw [← (hasLaw_twoWeight p).map_eq, Measure.map_apply (measurable_twoWeight _)
    (measurableSet_singleton _)]
  rw [show twoWeight p ⁻¹' {1} = Iic (p:ℝ) by
    ext t
    simp [twoWeight]]
  exact Rounding.uniform_le hp

theorem closed_bond_measure {p : ℝ≥0} (hp : p ≤ 1) (e : Bond) :
    field (twoPoint p).val {w | w e ≠ 1} = ↑(1-p) := by
  change field (twoPoint p).val (Function.eval e ⁻¹' ({1} : Set ℝ≥0)ᶜ) = _
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _).compl,
    (field_eval _ _).map_eq, prob_compl_eq_one_sub (measurableSet_singleton _),
    twoPoint_mass_one hp, ENNReal.coe_sub, ENNReal.coe_one]

namespace Coarse

/-- n=m−1. The first step vector is (m,0) and the second is (m−1,1). -/
def start (n : ℕ) (x : Vertex) : Vertex := (((n:ℤ)+1)*x.1 + n*x.2,x.2)

def tip (n : ℕ) (x : Vertex) (i : ℕ) : Vertex := ((start n x).1 + i,x.2)

def bonds (n : ℕ) (x : Vertex) : Finset Bond :=
  insert (signalBond (tip n x n,false))
    ((Finset.range (n+1)).image fun i => signalBond (tip n x i,true))

def good (n : ℕ) (x : Vertex) : Set Environment := {w | ∀ e ∈ bonds n x, w e = 1}

theorem bonds_card (n : ℕ) (x : Vertex) : (bonds n x).card ≤ n+2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans_eq (Finset.card_range _)) _)

theorem mem_bonds {n : ℕ} {x : Vertex} {e : Bond} (h : e ∈ bonds n x) :
    ∃ i ≤ n, ∃ b, signalBond (tip n x i,b) = e := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact ⟨n,le_rfl,false,rfl⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),true,rfl⟩

theorem unique_start {n i j : ℕ} {x y : Vertex} (hi : i ≤ n) (hj : j ≤ n)
    (he : tip n x i = tip n y j) : x = y := by
  have h (a b r s : ℤ) (hab : a < b) (hr : r ≤ n) (hs : 0 ≤ s) :
      ((n:ℤ)+1)*a + r < ((n:ℤ)+1)*b + s := by
    have h' := mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) (show (0:ℤ) ≤ n+1 by omega)
    rw [mul_add,mul_one] at h'
    omega
  simp only [tip,start,Prod.mk.injEq] at he
  have he' : ((n:ℤ)+1)*x.1 + i = ((n:ℤ)+1)*y.1 + j := by
    rw [he.2] at he
    omega
  refine Prod.ext ?_ he.2
  rcases lt_trichotomy x.1 y.1 with hh|hh|hh
  · exact ((h _ _ i j hh (by omega) (by omega)).ne he').elim
  · exact hh
  · exact ((h _ _ j i hh (by omega) (by omega)).ne he'.symm).elim

theorem bonds_disjoint (n : ℕ) :
    Pairwise fun x y => Disjoint (bonds n x : Set Bond) (bonds n y) := by
  intro x y hxy
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,b,rfl⟩ := mem_bonds he
  obtain ⟨j,hj,c,he⟩ := mem_bonds hf
  exact hxy (unique_start hi hj (congrArg Prod.fst (signalBond_injective he.symm)))

theorem local_good (n : ℕ) (x : Vertex) : localEvent (bonds n x) (good n x)ᶜ := by
  constructor
  · apply MeasurableSet.compl
    simp only [good,ofPred_forall]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  intro w v he hw hv
  apply hw
  exact fun e he' => (he he').trans (hv e he')

theorem failure {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (x : Vertex) :
    field (twoPoint p).val (good n x)ᶜ ≤ ↑(((n:ℝ≥0)+2)*(1-p)) := by
  let F := fun e : Bond => {w : Environment | w e ≠ 1}
  have hs : (good n x)ᶜ ⊆ ⋃ e ∈ bonds n x, F e := by
    intro w hw
    change ¬ ∀ e ∈ bonds n x, w e = 1 at hw
    push Not at hw
    obtain ⟨e,he,hne⟩ := hw
    exact mem_iUnion₂.mpr ⟨e,he,hne⟩
  apply ((measure_mono hs).trans (measure_biUnion_finset_le _ _)).trans
  simp only [F,closed_bond_measure hp,Finset.sum_const,nsmul_eq_mul,ENNReal.coe_mul]
  apply mul_le_mul_left
  exact_mod_cast bonds_card n x

theorem open_cluster {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ}
    (hq : ↑(((n:ℝ≥0)+2)*(1-p)) ≤ contourRate) :
    0 < field (twoPoint p).val {w | ∀ r : ℕ,
      ∃ x, GoodReach (fun z => w ∈ good n z) x ∧ x.1 + x.2 = r} := by
  apply peierls
  intro S
  rw [(localEvent.indep _ (local_good n) (bonds_disjoint n)).meas_biInter S]
  exact (Finset.prod_le_prod (fun i _ => (failure hp n i).trans hq)).trans_eq (Finset.prod_const _)

variable {x : Vertex} {n : ℕ} {w : Environment}

theorem run (hw : w ∈ good n x) (i : ℕ) (hi : i ≤ n+1) :
    Reach w (start n x) (tip n x i) := by
  induction i with
  | zero =>
    rw [show tip n x 0 = start n x by simp [tip,start]]
    exact .refl
  | succ i ih =>
    have he : w (signalBond (tip n x i,true)) = 1 :=
      hw _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
    have h : tip n x (i+1) = tip n x i + Contour.move true := by
      simp [tip,Contour.move,add_assoc]
    rw [h]
    apply (ih (by omega)).step _ _ he
    · simp [taxicab,Contour.move]
    · simp [time,Contour.move]; ring

theorem rise (hw : w ∈ good n x) :
    Reach w (start n x) (start n (x+(0,1))) := by
  have he : w (signalBond (tip n x n,false)) = 1 := hw _ (Finset.mem_insert_self ..)
  have h : start n (x+(0,1)) = tip n x n + Contour.move false := by
    simp [tip,start,Contour.move]; ring
  rw [h]
  apply (run hw n (by omega)).step _ _ he
  · simp [taxicab,Contour.move]
  · simp [time,Contour.move,add_assoc]

theorem embed (h : GoodReach (fun z => w ∈ good n z) x) :
    Reach w 0 (start n x) := by
  induction h with
  | zero =>
    rw [show start n 0 = 0 by simp [start]]
    exact .refl
  | @east x _ hw ih =>
    rw [show start n (x+(1,0)) = tip n x (n+1) by simp [start,tip]; ring]
    exact ih.trans (run hw _ le_rfl)
  | north _ hw ih => exact ih.trans (rise hw)

theorem long (h : ∀ r : ℕ, ∃ x, GoodReach (fun z => w ∈ good n z) x ∧ x.1+x.2 = r) :
    w ∈ longForward 0 (1-2/(n+1:ℝ)) := by
  intro R
  obtain ⟨x,hx,hr⟩ := h R
  have hx' := Contour.nonneg (Contour.site_iff.mpr hx)
  have ht : time (start n x) = ((n:ℤ)+1)*R := by
    rw [← hr]
    simp [time,start]
    ring
  have hu : (R:ℤ) ≤ time (start n x) := by
    rw [ht]
    exact le_mul_of_one_le_left (by positivity) (by omega)
  refine ⟨0,start n x,by simp,rfl,hu,?_,hx'.2,embed hx⟩
  have hf : (R:ℝ) = x.1 + (x.2:ℝ) := by exact_mod_cast hr.symm
  rw [ht]
  push_cast
  rw [sub_mul,div_mul_eq_mul_div,mul_left_comm (2:ℝ),mul_div_cancel_left₀ _ (by positivity)]
  simp only [start]
  push_cast
  rw [hf]
  nlinarith [show (0:ℝ) ≤ x.1 by exact_mod_cast hx'.1]

end Coarse

theorem near_axis_contact {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hq : ↑(((n:ℝ≥0)+2)*(1-p)) ≤ contourRate) :
    lawTime (twoPoint p) (diamondPoint (1-2/(n+1:ℝ))) = 1 := by
  have h : (2:ℝ) ≤ n+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  exact contact_of_longForward p (k:=0)
    (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity)))
    (sub_le_self _ (by positivity))
    ((Coarse.open_cluster hp hq).trans_le (measure_mono (fun _ hw => Coarse.long hw)))

/-- The explicit middle direction and Q used in §9.1. -/
theorem example_near_axis_contact :
    lawTime (twoPoint (1-(2:ℝ≥0)⁻¹^60)) (diamondPoint (1-2/(2^20:ℝ))) = 1 := by
  have h : (2:ℝ)^20 = (1048575:ℕ) + 1 := by norm_num
  rw [h]
  apply near_axis_contact (tsub_le_self) (by decide)
  rw [contourRate, ← ENNReal.coe_ofNat (n:=32), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_pow, ENNReal.coe_le_coe]
  have hb : (2:ℝ≥0)⁻¹^60 ≤ 1 := pow_le_one₀ zero_le (by norm_num)
  rw [tsub_tsub_cancel_of_le hb,← NNReal.coe_le_coe]
  push_cast
  norm_num

end Oriented

/-- Every direction strictly inside the sector has contact below probability one. -/
theorem contactThreshold_lt_one {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    contactThreshold s < 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (1-s))
  have hp : 0 < 1-s := sub_pos.mpr hs.2
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
    (Nat.cast_pos.mp ((by positivity : (0:ℝ) < 2 / (1-s)).trans hn)))
  have hdir : s ≤ 1-2/(n+1:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hp).mp hn]
  let q : ℝ≥0 := ((32:ℝ≥0)⁻¹)^4/(n+2)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    exact div_le_one_of_le₀ ((pow_le_one₀ zero_le (show (32:ℝ≥0)⁻¹ ≤ 1 by rw [← NNReal.coe_le_coe]; norm_num)).trans
      (le_trans (by norm_num : (1:ℝ≥0) ≤ 2) (le_add_of_nonneg_left zero_le))) (by positivity)
  have hc : ↑(((n:ℝ≥0)+2)*(1-(1-q))) ≤ contourRate := by
    rw [tsub_tsub_cancel_of_le hq', show (n+2:ℝ≥0)*q = ((32:ℝ≥0)⁻¹)^4 from
      mul_div_cancel₀ _ (by positivity)]
    rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, contourRate]
  have ht := Oriented.near_axis_contact (p:=1-q) tsub_le_self hn' hc
  apply lt_of_le_of_lt _ (tsub_lt_self zero_lt_one hq)
  rw [← twoPoint_contact_iff ⟨hs.1,hs.2.le⟩]
  exact ((lawTime_diamond_mono _ hs.1 hdir).trans_eq ht).antisymm
    (one_le_twoPoint _ ⟨hs.1,hs.2.le⟩)

end ProofAtlas.FPP.Lattice
