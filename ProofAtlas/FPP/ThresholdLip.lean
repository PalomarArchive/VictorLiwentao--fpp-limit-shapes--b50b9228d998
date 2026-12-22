module

public import ProofAtlas.FPP.StrictThreshold

/-! # A quantitative continuity bound for directional contact thresholds -/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
namespace Oriented

def Sprinkle : Prop :=
  ∀ {p q : ℝ≥0}, p ≤ q → q ≤ 1 → ∀ n : ℕ,
    (∫ w, (right n 0 w : ℝ) ∂field (twoPoint p).val) +
      (n:ℝ)*((q:ℝ)-p)*(field (twoPoint p).val).real {w | 0 < right n 0 w} ≤
      ∫ w, (right n 0 w : ℝ) ∂field (twoPoint q).val

private theorem right_int (p : ℝ≥0) (n : ℕ) :
    Integrable (fun w ↦ (right n 0 w : ℝ)) (field (twoPoint p).val) := by
  refine Integrable.mono' (integrable_const (n : ℝ)) (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hl : 0 ≤ (right n 0 w : ℝ) := by exact_mod_cast (by simpa using right_floor n 0 w :
    (0:ℤ) ≤ right n 0 w)
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  exact_mod_cast right_le n 0 w

theorem contact_expected (p : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint s) = 1) (n : ℕ) :
    (1+s)*n ≤ 2 * ∫ w, (right n 0 w : ℝ) ∂field (twoPoint p).val := by
  have h := contact_right_lower p hs hc n 0
  unfold rightScore at h
  rw [integral_sub ((right_int p n).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  linarith

theorem contact_positive (p : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : lawTime (twoPoint p) (diamondPoint s) = 1) {n : ℕ} (hn : 0 < n) :
    1/2 ≤ (field (twoPoint p).val).real {w | 0 < right n 0 w} := by
  let A := {w | 0 < right n 0 w}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (right_measurable n 0)
  have hle (w : Environment) : (right n 0 w : ℝ) ≤ A.indicator (fun _ ↦ (n:ℝ)) w := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact_mod_cast right_le n 0 w
    rw [indicator_of_notMem hw]
    exact_mod_cast (not_lt.mp hw : right n 0 w ≤ 0)
  have he := integral_mono (right_int p n) ((integrable_const _).indicator hA) hle
  rw [integral_indicator_const _ hA,smul_eq_mul] at he
  unfold A at he
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_right _ hp
  linarith [contact_expected p hs hc n,mul_nonneg hs.1 hp.le]

private theorem expected_le (q : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ w, (right n 0 w : ℝ) ∂field (twoPoint q).val) ≤
      (1+t)*n/2 + (field (twoPoint q).val).real {w | t*n ≤ rightScore n 0 w}*n := by
  let A := {w | t*n ≤ rightScore n 0 w}
  have hA : MeasurableSet A := measurableSet_le measurable_const (rightScore_measurable n 0)
  have hle (w : Environment) :
      (right n 0 w : ℝ) ≤ (1+t)*n/2 + A.indicator (fun _ ↦ (n:ℝ)) w := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact (show (right n 0 w : ℝ) ≤ n by exact_mod_cast right_le n 0 w).trans
        (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hw]
    change ¬t*n ≤ 2*(right n 0 w : ℝ) - n at hw
    linarith
  refine le_trans (integral_mono (right_int q n)
    ((integrable_const _).add ((integrable_const _).indicator hA)) hle) ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_const, probReal_univ,one_smul,integral_indicator_const _ hA,smul_eq_mul]

theorem Sprinkle.contact (h : Sprinkle) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) {p q : ℝ≥0} (hp : lawTime (twoPoint p) (diamondPoint s) = 1)
    (hpq : p ≤ q) (hq : q ≤ 1) (hgap : t-s < (q:ℝ)-p) :
    lawTime (twoPoint q) (diamondPoint t) = 1 := by
  by_contra! hc
  have htail := rightScore_upper (twoPoint q) ht.1
    (lt_of_le_of_ne (one_le_twoPoint q ht) (Ne.symm hc))
  have hd : 0 < ((q:ℝ)-p-(t-s))/2 := by linarith
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (htail.eventually (gt_mem_nhds hd))).exists
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ := contact_expected p hs hp n
  have h₂ := mul_le_mul_of_nonneg_left (contact_positive p hs hp hn)
    (mul_nonneg hn'.le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hpq)))
  have h₃ := (h hpq hq n).trans (expected_le q ht.1 n)
  have h₄ := mul_lt_mul_of_pos_right he hn'
  linarith only [h₁,h₂,h₃,h₄]

end Oriented

theorem contactThreshold_sub_le (h : Oriented.Sprinkle) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    (contactThreshold t : ℝ) - contactThreshold s ≤ t-s := by
  by_contra! hr
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (show (contactThreshold s : ℝ) + (t-s) <
      contactThreshold t by linarith)
  have hp : (contactThreshold s : ℝ) ≤ r := by linarith
  let q : ℝ≥0 := ⟨r,(NNReal.coe_nonneg _).trans hp⟩
  have hq : q < contactThreshold t := NNReal.coe_lt_coe.mp hr₂
  exact hq.not_ge ((twoPoint_contact_iff ht _).mp (h.contact hs ht
    (contactThreshold_spec hs) (NNReal.coe_le_coe.mp hp) (hq.le.trans (contactThreshold_le_one ht))
    (by change t-s < r - _; linarith)))

theorem contactThreshold_lipschitz_of_sprinkle (h : Oriented.Sprinkle) :
    LipschitzOnWith 1 contactThreshold (Icc (0:ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one,one_mul,NNReal.dist_eq,Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_sub_comm x y,abs_of_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (contactThreshold_mono hx hy hxy))),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact contactThreshold_sub_le h hx hy hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (contactThreshold_mono hy hx hxy))),
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact contactThreshold_sub_le h hy hx hxy

end ProofAtlas.FPP.Lattice
