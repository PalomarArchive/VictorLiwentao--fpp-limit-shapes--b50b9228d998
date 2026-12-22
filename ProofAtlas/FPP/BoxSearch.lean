module

public import ProofAtlas.FPP.BoxStage
public import ProofAtlas.FPP.PlanSequence

/-!
# Terminating rational interpolation algorithm, Theorem 1.2

Strict separation survives both mesh approximation of the parameter
rectangle and the independent finite-table errors. All sufficiently large
stages therefore succeed. The executable search takes the first such
stage and breaks ties by the lexicographic order on rational endpoints.
-/

@[expose] public section

namespace ProofAtlas.FPP.Lattice

open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal

variable {d k j : ℕ} {S : Fin d → ℚ} {ε : ℚ}

namespace BoxSearch
open Layers Layers.Mesh

theorem tol_tendsto : Tendsto (fun n => (tol n:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => 2*n-1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp; omega) tendsto_id
  simpa only [tol,Rat.cast_mul,Rat.cast_ofNat,Function.comp_apply,mul_zero] using
    (errorRat_tendsto.comp hn).const_mul (2:ℝ)

theorem ordered_stage {T : QData j} (hT : Ordered (realData T)) (e : Fin d → Slot j)
    (he : ∀ i, T (e i) = S i) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (stage j S ε n).Nonempty := by
  obtain ⟨D⟩ := hT.plan (Real.toNNReal_pos.mpr (Rat.cast_pos.mpr hε))
  obtain ⟨a,b,hb⟩ := plan_sequence D
  have ht (i) : T i ∈ Icc (0:ℚ) 1 := by
    have hi : (T i:ℝ) ∈ Icc (0:ℝ) 1 := hT.mem i
    exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
  have hlist : ∀ᶠ n in atTop, T ∈ lists j n := by
    simp only [lists,Fintype.mem_piFinset]
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (T i).den,eventually_ge_atTop (1:ℕ)] with n hn hn'
    refine LowerSearch.mem_coordinates hn ?_
    rw [abs_of_nonneg (Rat.cast_nonneg.mpr (ht i).1)]
    exact (show (T i:ℝ) ≤ 1 by exact_mod_cast (ht i).2).trans (by exact_mod_cast hn')
  have htol : ∀ᶠ n in atTop, ∀ i, (tol n:ℝ) < (D.right i - D.left i)/12 :=
    eventually_all.mpr fun i => tol_tendsto.eventually
      (gt_mem_nhds (div_pos (sub_pos.mpr (D.output_gap i)) (by norm_num)))
  filter_upwards [eventually_gt_atTop 0,hlist,hb,htol] with n hn hT' hB hδ
  obtain ⟨hab,hc,hr,hg⟩ := hB
  have ha (i) := (hab i).2.2
  have hr' : (cost (b n):ℚ) / n < ε := by
    apply Rat.cast_lt (K:=ℝ) |>.mp
    rw [Real.coe_toNNReal _ (Rat.cast_pos.mpr hε).le] at hr
    simpa only [Rat.cast_div,Rat.cast_natCast] using hr
  have hh : pass n T (a n) (b n) ε := by
    rw [pass,decide_eq_true_eq]
    refine ⟨hn,ht,ha,hc,hr',fun i => ?_⟩
    obtain ⟨ha',hb'⟩ := update_bound ha hc i
    have h1 := (abs_le.mp (estimate_error hn ha' i (ht i))).2
    have h2 := (abs_le.mp (estimate_error hn hb' i (ht i))).1
    apply Rat.cast_lt (K:=ℝ) |>.mp
    rw [low,high,Rat.cast_add,Rat.cast_sub]
    linarith only [h1,h2,(hg i).1,(hg i).2,hδ i]
  let x : Candidate j d := ((T,e),a n,b n)
  refine ⟨endpoints n x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_,?_⟩)⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hT',Finset.mem_univ e⟩,
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hab i).1,
        Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hab i).2.1⟩⟩
  · simp only [x,check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨he,hh⟩

theorem terminates (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) : ∃ n, (stage (k-1) S ε n).Nonempty := by
  obtain ⟨T,hT,e,he⟩ := complete (j:=k-1) hs hi (by omega)
  exact (ordered_stage hT e he hε).exists

end BoxSearch

open BoxSearch

/-- An executable search depending only on k, the rational samples and
the positive rational tolerance. Indexing of the output follows S. -/
def rationalBox (k : ℕ) (S : Fin d → ℚ) (ε : ℚ)
    (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) : Output d :=
  first _ (Nat.find_spec (terminates hk hs hi hd hε))

/-- Every point in the computed product of rational intervals is
realized by both required kinds of laws. -/
theorem rationalBox_spec (hk : 0 < k) (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    Realized k S ε (rationalBox k S ε hk hs hi hd hε) := by
  have h := stage_sound hi hε (first_mem _ (Nat.find_spec (terminates hk hs hi hd hε)))
  rwa [Nat.sub_add_cancel hk] at h

end ProofAtlas.FPP.Lattice
