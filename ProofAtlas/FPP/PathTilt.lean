module

public import ProofAtlas.FPP.UpperRat
public import ProofAtlas.FPP.LawNorm
public import Mathlib.Probability.Independence.Integration

/-! # Exponential comparison via the weighted simple path sum -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice
namespace PathTilt

open Real (exp)

variable {d b : ℕ} {y : Vertex} {V : Finset Vertex} {l : List Bond}

theorem nodup (h : l ∈ search d V 0 y) : l.Nodup := by
  induction d generalizing V y l with
  | zero => simp [search] at h
  | succ d ih =>
    rw [search] at h
    by_cases hy : y ∈ V
    swap
    · simp [hy] at h
    rw [ite_eq_right (not_not.mpr hy)] at h
    split_ifs at h with hy'
    · rw [Finset.mem_singleton.mp h]; simp
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    split_ifs at hz with hadj
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      refine List.nodup_cons.mpr ⟨fun hm => ?_,ih hl⟩
      obtain ⟨u,hu,v,hv,he⟩ := (search_route hl).edges _ hm
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Finset.notMem_erase _ _ hv
      · exact Finset.notMem_erase _ _ hu
    simp at hz

def neighbors (x : Vertex) : Finset Vertex :=
  {(x.1-1,x.2),(x.1+1,x.2),(x.1,x.2+1),(x.1,x.2-1)}

theorem mem_neighbors {x : Vertex} : y ∈ neighbors x ↔ taxicab y x = 1 := by
  simp only [neighbors,Finset.mem_insert,Finset.mem_singleton,taxicab,Prod.ext_iff]
  omega

def rate (s : ℝ) (z : Vertex) := exp (-s * z.1)

theorem sum_neighbors (s : ℝ) (x : Vertex) :
    ∑ y ∈ neighbors x, rate s y = (exp s + exp (-s) + 2)*rate s x := by
  unfold neighbors
  rw [Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp),
    Finset.sum_insert (by simp; omega),Finset.sum_singleton,add_mul,add_mul]
  simp only [rate,Int.cast_sub,Int.cast_one,Int.cast_add, ← Real.exp_add]
  ring_nf

theorem path_sum {a s : ℝ} (ha : 0 ≤ a) (h : a * (exp s + exp (-s) + 2) ≤ 1)
    (d : ℕ) (V : Finset Vertex) (y : Vertex) :
    ∑ l ∈ search d V 0 y, a ^ l.length ≤ rate s y := by
  induction d generalizing V y with
  | zero => simp [search,rate,(Real.exp_pos _).le]
  | succ d ih =>
    rw [search]
    by_cases hy : y ∈ V
    swap
    · simp [hy,rate,(Real.exp_pos _).le]
    rw [ite_eq_right (not_not.mpr hy)]
    by_cases hy' : 0 = y
    · subst y
      simp [rate]
    rw [ite_eq_right hy']
    let next (z : Vertex) := (search d (V.erase y) 0 z).image (List.cons s(z,y))
    have hd : (neighbors y : Set Vertex).PairwiseDisjoint next := by
      intro z _ u _ hzu
      apply Finset.disjoint_left.mpr
      intro l hl h
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨r,_,he⟩ := Finset.mem_image.mp h
      rcases Sym2.eq_iff.mp (List.cons.inj he).1 with ⟨rfl,_⟩ | ⟨rfl,rfl⟩ <;> exact hzu rfl
    refine le_trans (b := ∑ l ∈ (neighbors y).biUnion next, a ^ l.length)
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ?_
    · intro l hl
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hl
      split_ifs at hz with hadj
      · exact Finset.mem_biUnion.mpr ⟨z,mem_neighbors.mpr hadj,hz⟩
      simp at hz
    rw [Finset.sum_biUnion hd]
    refine le_trans (b := ∑ z ∈ neighbors y, a * rate s z) ?_ ?_
    · refine Finset.sum_le_sum fun z _ => ?_
      unfold next
      rw [Finset.sum_image (by
        intro u _ v _ he; exact (List.cons.inj he).2)]
      simp_rw [List.length_cons,pow_succ',← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _ _) ha
    rw [← Finset.mul_sum,sum_neighbors,← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h

def factor (t : ℝ) (x : ℝ≥0) : ℝ := exp (-t*x)

@[fun_prop] theorem factor_continuous (t : ℝ) : Continuous (factor t) := by
  unfold factor
  fun_prop

variable {s t : ℝ}

theorem factor_bound (ht : 0 ≤ t) (x : ℝ≥0) : ‖factor t x‖ ≤ 1 := by
  rw [factor,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (NNReal.coe_nonneg _)

theorem factor_anti (ht : 0 ≤ t) : Antitone (factor t) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (NNReal.coe_le_coe.mpr h) (neg_nonpos.mpr ht))

theorem path_integral (ν : ProbabilityMeasure ℝ≥0) (hl : l.Nodup) (t : ℝ) :
    (∫ w : Environment, factor t (l.map w).sum ∂field ν) =
      (∫ x, factor t x ∂ν.toMeasure)^l.length := by
  have he (w : Environment) :
      factor t (l.map w).sum = ∏ e : l.toFinset, factor t (w e) := by
    rw [← List.sum_toFinset w hl,Finset.prod_coe_sort l.toFinset (fun e => factor t (w e))]
    simp only [factor,NNReal.coe_sum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  have hi := (field_indep ν).precomp
    (Subtype.val_injective (p := fun e => e ∈ l.toFinset))
  refine (hi.integral_fun_prod_comp (f := fun _ => factor t)
    (fun e => (field_eval ν e).aemeasurable)
    (fun _ => (factor_continuous t).aestronglyMeasurable)).trans ?_
  have he' (e : l.toFinset) :
      (∫ w : Environment, factor t (w e) ∂field ν) = ∫ x, factor t x ∂ν.toMeasure :=
    (field_eval ν e).integral_comp (factor_continuous t).aestronglyMeasurable
  change (∏ e : l.toFinset, ∫ w : Environment, factor t (w e) ∂field ν) = _
  simp [he',List.toFinset_card_of_nodup hl]

theorem box_estimate (ν : ProbabilityMeasure ℝ≥0) (ht : 0 ≤ t)
    (h : (∫ x, factor t x ∂ν.toMeasure) * (exp s + exp (-s) + 2) ≤ 1)
    (hb : radius y + 2 ≤ b) :
    (∫ w, factor t (boxTime b y w) ∂field ν) ≤ rate s y := by
  let S := paths (Rounding.square b) 0 y
  let f (l : List Bond) (w : Environment) := factor t (l.map w).sum
  have hi (l) : Integrable (f l) (field ν) := by
    have hc : Continuous (fun w : Environment => (l.map w).sum) := by
      induction l with
      | nil => exact continuous_const
      | cons e l ih => exact (continuous_apply e).add ih
    exact (integrable_const 1).mono' ((factor_continuous t).comp hc).aestronglyMeasurable
      (ae_of_all _ fun _ => factor_bound ht _)
  have hf : Integrable (fun w => factor t (boxTime b y w)) (field ν) :=
    (integrable_const 1).mono' (((factor_continuous t).comp
      (boxTime_continuous hb)).aestronglyMeasurable) (ae_of_all _ fun _ => factor_bound ht _)
  refine le_trans (b := ∫ w : Environment, ∑ l ∈ S, f l w ∂field ν)
    (integral_mono hf (integrable_finsetSum _ (fun l _ => hi l)) ?_) ?_
  · intro w
    obtain ⟨l,hl,he⟩ := Finset.exists_mem_eq_inf' (Rounding.path_exists hb)
      (fun p => (p.map w).sum)
    have hle : (l.map w).sum ≤ boxTime b y w := by
      rw [← he]
      refine le_csInf (trip_nonempty hb _) fun c hc => ?_
      obtain ⟨p,hp,hpc⟩ := Rounding.trip_to_route hc
      obtain ⟨r,hr,hrc⟩ := paths_dominates hp w
      exact (Finset.inf'_le _ hr).trans (hrc.trans_eq hpc)
    exact (factor_anti ht hle).trans (Finset.single_le_sum
      (f := fun r => f r w) (fun _ _ => (Real.exp_pos _).le) hl)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  refine le_trans (b := ∑ l ∈ S, (∫ x, factor t x ∂ν.toMeasure)^l.length) (le_of_eq ?_)
    (path_sum (integral_nonneg fun _ => (Real.exp_pos _).le) h _ _ _)
  exact Finset.sum_congr rfl fun l hl => path_integral ν (nodup hl) _

theorem passage_estimate (ν : ProbabilityMeasure ℝ≥0) (ht : 0 ≤ t)
    (h : (∫ x, factor t x ∂ν.toMeasure) * (exp s + exp (-s) + 2) ≤ 1)
    (y : Vertex) :
    (∫ w, factor t (passageTime y w) ∂field ν) ≤ rate s y := by
  let F (n : ℕ) (w : Environment) := factor t (boxTime (radius y + 2 + n) y w)
  have hm (n) : Continuous (F n) :=
    (factor_continuous t).comp (boxTime_continuous (by omega))
  apply le_of_tendsto_of_tendsto' (tendsto_integral_of_dominated_convergence (F := F)
    (fun _ => 1) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun w => factor_bound ht _)) (ae_of_all _ fun w =>
      (factor_continuous t).continuousAt.tendsto.comp (tendsto_boxTime y w))) tendsto_const_nhds
  exact fun n => box_estimate ν ht h (by omega)

theorem mean_lower (ν : AdmissibleLaw) (ht : 0 ≤ t)
    (h : (∫ x, factor t x ∂ν.val.toMeasure) * (exp s + exp (-s) + 2) ≤ 1)
    (y : Vertex) :
    s * y.1 ≤ t * (∫ w, travel y w ∂field ν.val) := by
  have hi := travel_integrable_admissible ν y
  have hi' : Integrable (fun w => factor t (passageTime y w)) (field ν.val) :=
    (integrable_const 1).mono' (((factor_continuous t).measurable.comp
      (passageTime_upperSemicontinuous y).measurable).aestronglyMeasurable)
        (ae_of_all _ fun _ => factor_bound ht _)
  have h₁ := integral_mono (μ := field ν.val)
    (((integrable_const (s*y.1)).sub (hi.const_mul t)).add (integrable_const 1))
    (hi'.const_mul (exp (s*y.1))) (fun w => by
      change s*y.1 - t * travel y w + 1 ≤ exp (s*y.1) * factor t (passageTime y w)
      rw [factor, ← Real.exp_add,neg_mul,← sub_eq_add_neg]
      exact Real.add_one_le_exp _)
  have h₂ := mul_le_mul_of_nonneg_left (passage_estimate ν.val ht h y)
    (Real.exp_pos (s*y.1)).le
  rw [rate, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at h₂
  simp only [Pi.add_apply,Pi.sub_apply] at h₁
  have hi'' : Integrable (fun w => t * travel y w) (field ν.val) := hi.const_mul t
  have hi''' : Integrable (fun w => s*y.1 - t * travel y w) (field ν.val) :=
    (integrable_const _).sub hi''
  rw [integral_add hi''' (integrable_const 1),integral_sub (integrable_const _) hi'',
    integral_const_mul,integral_const_mul] at h₁
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at h₁
  linarith only [h₁,h₂]

theorem law_lower (ν : AdmissibleLaw) (ht : 0 < t)
    (h : (∫ x, factor t x ∂ν.val.toMeasure) * (exp s + exp (-s) + 2) ≤ 1)
    (v : Plane) : s * v.1 ≤ t * lawTime ν v := by
  have hz (z : Vertex) : s * (point z).1 ≤ t * lawTime ν (point z) := by
    rw [← div_le_iff₀' ht,lawTime_eq_inf]
    apply le_csInf (nonempty_Ici.image _)
    rintro _ ⟨n,hn,rfl⟩
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ ht hp]
    have hm := mean_lower ν ht.le h (n • z)
    simp only [point, Prod.fst_mul,Prod.fst_natCast,nsmul_eq_mul, Int.cast_mul,Int.cast_natCast] at hm ⊢
    linarith only [hm]
  have hs (u : Sample) : s * (location u).1 ≤ t * lawTime ν (location u) := by
    simp only [location,lawTime_smul,Prod.smul_fst,smul_eq_mul,
      abs_of_nonneg (show 0 ≤ (u.2.val:ℝ)⁻¹ by positivity)]
    rw [mul_left_comm s,mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (hz _) (by positivity)
  have hf : Continuous (fun u : Plane => s * u.1) := continuous_const.mul continuous_fst
  have hg : Continuous (fun u => t * lawTime ν u) := continuous_const.mul (lawTime_continuous ν)
  exact le_of_tendsto_of_tendsto' ((hf.tendsto v).comp (tendsto_location v))
    ((hg.tendsto v).comp (tendsto_location v)) (fun _ => hs _)

end PathTilt

end ProofAtlas.FPP.Lattice
