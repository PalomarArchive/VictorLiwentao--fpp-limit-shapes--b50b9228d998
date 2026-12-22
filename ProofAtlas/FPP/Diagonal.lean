module

public import ProofAtlas.FPP.Endpoint

/-!
# High-density oriented survival and diagonal contact
Apply the anchored contour directly to the two independent forward
bonds at each vertex. Averaging a reached point with its reflection
across the diagonal gives the contact argument without choosing a side.
-/

@[expose] public noncomputable section

namespace ProofAtlas.FPP.Lattice.Oriented
open Set MeasureTheory
open scoped NNReal ENNReal

def survives : Set Environment :=
  {w | ∀ n : ℕ, ∃ x, Reach w 0 x ∧ time x = n}

theorem survives_pos {p : ℝ≥0} (hp : p ≤ 1) (hq : 1-p ≤ (16:ℝ≥0)⁻¹^2) :
    0 < field (twoPoint p).val survives := by
  let G := fun u : Contour.Signal => {w : Environment | w (signalBond u) = 1}
  have hG : ∀ u, localEvent {signalBond u} (G u)ᶜ := by
    intro u
    refine ⟨(measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl,?_⟩
    exact fun _ _ he hw hv => hw ((he (mem_singleton _)).trans hv)
  have hd : Pairwise fun u v => Disjoint ({signalBond u} : Set Bond) {signalBond v} :=
    fun _ _ h => disjoint_singleton.mpr (signalBond_injective.ne h)
  have hi := localEvent.indep (twoPoint p).val hG hd
  have hm (S : Finset Contour.Signal) : field (twoPoint p).val (⋂ u ∈ S, (G u)ᶜ) ≤
      ((16:ℝ≥0∞)⁻¹)^(2*S.card) := by
    rw [hi.meas_biInter S,pow_mul]
    refine (Finset.prod_le_prod (fun u _ => ?_)).trans_eq (Finset.prod_const _)
    have h := closed_bond_measure hp (signalBond u)
    refine h.trans_le ?_
    simpa only [ENNReal.coe_pow,ENNReal.coe_inv (by norm_num : (16:ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr hq
  have he {w : Environment} {x : Vertex} (h : Contour.Reach (fun u => w ∈ G u) x) :
      Reach w 0 x := by
    induction h with
    | zero => exact .refl
    | @step x b _ hb ih =>
      apply ih.step _ _ hb
      · cases b <;> simp [Contour.move,taxicab]
      · cases b <;> simp [Contour.move,time] <;> ring
  apply (Contour.bond_peierls _ G hm).trans_le
  apply measure_mono
  intro w hw n
  obtain ⟨x,hx,ht⟩ := hw n
  exact ⟨x,he hx,ht⟩

theorem diagonal_lower (ν : AdmissibleLaw) {x : Vertex} {n : ℕ} (ht : time x = n) :
    n * lawTime ν (diamondPoint 0) ≤ lawTime ν (point x) := by
  have h := lawTime_add_le ν (point x) ((point x).2,(point x).1)
  have hs : lawTime ν ((point x).2,(point x).1) = lawTime ν (point x) := by
    rw [lawTime,planeTime_swap,lawTime]
  have hn : (x.1:ℝ) + x.2 = n := by exact_mod_cast ht
  have he : point x + ((point x).2,(point x).1) = (2*(n:ℝ)) • diamondPoint 0 := by
    ext <;> simp [point,diamondPoint] <;> linarith
  rw [he,lawTime_smul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)),hs] at h
  linarith only [h]

theorem diagonal_contact {p : ℝ≥0} (hp : p ≤ 1) (hq : 1-p ≤ (16:ℝ≥0)⁻¹^2) :
    lawTime (twoPoint p) (diamondPoint 0) = 1 := by
  refine le_antisymm ?_ (one_le_twoPoint p ⟨le_rfl,zero_le_one⟩)
  by_contra! hg
  apply (survives_pos hp hq).ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [normalized_limit.ae_lawTime (twoPoint p)] with w hw
  intro hs
  let ε := (lawTime (twoPoint p) (diamondPoint 0)-1)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hn,hn'⟩ := ((hw ε hε).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨x,hx,ht⟩ := hs (2*n)
  have hp := hx.coordinates
  have hr : n ≤ radius x ∧ radius x ≤ 2*n := by
    unfold time at ht
    simp only [Prod.fst_zero,Prod.snd_zero] at hp
    unfold radius
    omega
  have hl := diagonal_lower (twoPoint p) ht
  have hu := hx.travel_le
  rw [travel_zero,ht,show time 0 = 0 from rfl] at hu
  have hr' : (radius x:ℝ) ≤ 2*n := by exact_mod_cast hr.2
  have hle := (abs_le.mp (hn x hr.1)).1
  have hh : (0:ℝ) < n := by exact_mod_cast hn'
  push_cast at hl hu
  have hx' : lawTime (twoPoint p) (diamondPoint 0) = 1 + 2*ε := by unfold ε; ring
  rw [hx'] at hl
  linarith only [hl, hu, hle, mul_pos hh hε, mul_le_mul_of_nonneg_left hr' hε.le]

theorem example_diagonal_contact :
    lawTime (twoPoint (1-(2:ℝ≥0)⁻¹^9)) (diamondPoint 0) = 1 := by
  apply diagonal_contact tsub_le_self
  rw [tsub_tsub_cancel_of_le (pow_le_one₀ zero_le (by norm_num)),← NNReal.coe_le_coe]
  norm_num

end ProofAtlas.FPP.Lattice.Oriented
