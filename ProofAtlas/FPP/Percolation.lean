module

public import ProofAtlas.FPP.Interior
public import ProofAtlas.FPP.Symmetry

/-! # The bond percolation threshold from zero-cost connections
A bond is open if it has cost zero. The critical probability is defined
using i.i.d. uniforms, coupled for the entire unit interval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

variable {U V : Set Vertex} {x y z : Vertex} {w v : Environment}

/-- Connectivity within U by open nearest-neighbour bonds. -/
def Link (U : Set Vertex) (w : Environment) (x y : Vertex) : Prop :=
  ∃ l, Route U x y l ∧ ∀ e ∈ l, w e = 0

theorem Link.refl (hx : x ∈ U) : Link U w x x := ⟨[], Route.stay hx, by simp⟩

theorem Link.finish (h : Link U w x y) : y ∈ U := by
  obtain ⟨_, p, _⟩ := h
  exact p.finish

theorem Link.snoc (h : Link U w x y) (hz : z ∈ U) (hadj : taxicab y z = 1)
    (hopen : w s(y,z) = 0) : Link U w x z := by
  obtain ⟨_, p, hp⟩ := h
  refine ⟨_, p.snoc hz hadj, fun e he ↦ ?_⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact hopen
  exact hp _ he

theorem Link.step (hx : x ∈ U) (hy : y ∈ U) (hadj : taxicab x y = 1)
    (hopen : w s(x,y) = 0) : Link U w x y :=
  (Link.refl hx).snoc hy hadj hopen

theorem Link.trans (h : Link U w x y) (g : Link U w y z) : Link U w x z := by
  obtain ⟨_, p, hp⟩ := g
  induction p with
  | stay => exact h
  | snoc p hz hadj ih =>
    exact (ih (fun _ he ↦ hp _ (List.mem_cons_of_mem _ he))).snoc hz hadj
      (hp _ List.mem_cons_self)

theorem Link.symm (h : Link U w x y) : Link U w y x := by
  obtain ⟨_, p, hp⟩ := h
  induction p with
  | stay hx => exact Link.refl hx
  | snoc p hz hadj ih =>
    exact (Link.step hz p.finish (by simp only [taxicab] at *; omega)
      (by rw [Sym2.eq_swap]; exact hp _ List.mem_cons_self)).trans
        (ih (fun _ he ↦ hp _ (List.mem_cons_of_mem _ he)))

theorem Link.mono (h : Link U w x y) (hUV : U ⊆ V)
    (hwv : ∀ e ∈ bondsIn U, w e = 0 → v e = 0) : Link V v x y := by
  obtain ⟨_, p, hp⟩ := h
  refine ⟨_, ?_, fun e he ↦ hwv e (p.edges e he) (hp e he)⟩
  clear hp
  induction p with
  | stay hx => exact Route.stay (hUV hx)
  | snoc p hz hadj ih => exact ih.snoc (hUV hz) hadj

theorem Link.trip (h : Link U w x y) : ∃ b, Trip b w x y 0 := by
  obtain ⟨_, p, hp⟩ := h
  induction p with
  | stay hx => exact ⟨_, Trip.stay le_rfl⟩
  | @snoc y z l p hz hadj ih =>
    obtain ⟨b, hb⟩ := ih (fun _ he ↦ hp _ (List.mem_cons_of_mem _ he))
    let d := max b (max (radius y) (radius z))
    have hs : Trip d w y z (w s(y,z)) := Trip.step (by unfold d; omega) (by unfold d; omega) hadj
    rw [hp _ List.mem_cons_self] at hs
    exact ⟨d, by simpa using (hb.enlarge (le_max_left _ _)).append hs⟩

theorem link_measurable (U : Set Vertex) (x y : Vertex) :
    MeasurableSet {w | Link U w x y} := by
  suffices h : {w | Link U w x y} = ⋃ l : List Bond, ⋃ _ : Route U x y l,
      ⋂ e ∈ l, {w : Environment | w e = 0} by
    rw [h]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurable_pi_apply _ (measurableSet_singleton _)
  ext w
  simp [Link]

/-- The cluster of the origin is unbounded. -/
def infiniteCluster : Set Environment :=
  {w | ∀ n : ℕ, ∃ z, n ≤ radius z ∧ Link univ w 0 z}

theorem infiniteCluster_measurable : MeasurableSet infiniteCluster := by
  rw [show infiniteCluster = ⋂ n, ⋃ z, ⋃ _ : n ≤ radius z, {w | Link univ w 0 z} by
    ext w; simp [infiniteCluster]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion
    fun _ ↦ link_measurable ..

theorem infiniteCluster_mono (h : w ∈ infiniteCluster)
    (hwv : ∀ e, w e = 0 → v e = 0) : v ∈ infiniteCluster := by
  intro n
  obtain ⟨z, hz, hlink⟩ := h n
  exact ⟨z, hz, hlink.mono Subset.rfl (fun e _ ↦ hwv e)⟩

/-- Cost 0 on open bonds, cost 1 on closed bonds. -/
def openMark (p : ℝ≥0) (u : ℝ) : ℝ≥0 := if u ≤ p then 0 else 1

theorem openMark_measurable (p : ℝ≥0) : Measurable (openMark p) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Probability of an infinite open component through the origin in
ordinary i.i.d. Bernoulli bond percolation on the square lattice. -/
def theta (p : ℝ≥0) : ℝ≥0∞ :=
  draws Rounding.uniform {u | openMark p ∘ u ∈ infiniteCluster}

theorem theta_mono : Monotone theta := by
  intro p q hpq
  apply measure_mono
  intro u hu
  apply infiniteCluster_mono hu
  intro e he
  simp [openMark] at he ⊢
  exact he.trans (NNReal.coe_le_coe.mpr hpq)

theorem theta_one : theta 1 = 1 := by
  apply (mem_ae_iff_prob_eq_one (infiniteCluster_measurable.preimage
    (measurable_pi_iff.mpr fun _ ↦ (openMark_measurable 1).comp (measurable_pi_apply _)))).mp
  have h (e : Bond) : ∀ᵐ u : Bond → ℝ ∂draws Rounding.uniform, u e ≤ 1 := by
    have hp := (measurePreserving_eval_infinitePi
      (fun _ : Bond ↦ Rounding.uniform) e).quasiMeasurePreserving
    exact hp.ae (ae_restrict_mem measurableSet_Ioc |>.mono fun _ h ↦ h.2)
  filter_upwards [ae_all_iff.mpr h] with u hu
  intro n
  have hlink : Link univ (openMark 1 ∘ u) 0 (n,0) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact Link.refl (mem_univ _)
    | succ n ih =>
      exact ih.snoc (mem_univ _) (by simp [taxicab]) (by simp [openMark, hu])
  exact ⟨_, by simp [radius], hlink⟩

/-- The standard critical bond probability p_c(2). -/
def bondThreshold : ℝ≥0 := sInf {p | 0 < theta p}

theorem bondThreshold_le_one : bondThreshold ≤ 1 :=
  csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (show 0 < theta 1 by rw [theta_one]; exact zero_lt_one)

theorem le_bondThreshold {p : ℝ≥0} (hp : theta p = 0) : p ≤ bondThreshold := by
  apply le_csInf ⟨1, show 0 < theta 1 by rw [theta_one]; exact zero_lt_one⟩
  intro q hq
  exact le_of_not_gt fun h ↦ (show 0 < theta q from hq).not_ge
    ((theta_mono h.le).trans_eq hp)

def bernoulli (p : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨Rounding.uniform.map (openMark p), ⟨by rw [Measure.map_apply (openMark_measurable p)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

theorem theta_eq (p : ℝ≥0) : theta p = field (bernoulli p) infiniteCluster :=
  (field_law (P := Rounding.uniform) (ρ := bernoulli p) (openMark_measurable p)
    ⟨(openMark_measurable p).aemeasurable,rfl⟩).measure_eq infiniteCluster_measurable

def indicatorCost (x : ℝ≥0) : ℝ≥0 := if x = 0 then 0 else 1

theorem indicatorCost_measurable : Measurable indicatorCost :=
  Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

theorem indicatorCost_law (ν : ProbabilityMeasure ℝ≥0) :
    HasLaw indicatorCost (bernoulli (ν {0})) ν.toMeasure := by
  refine ⟨indicatorCost_measurable.aemeasurable, ?_⟩
  have hp : ν {0} ≤ 1 := ProbabilityMeasure.apply_le_one _ _
  have hcoe : ν.toMeasure {0} = (ν {0} : ℝ≥0∞) := by
    rw [ProbabilityMeasure.coeFn_def]
    exact (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  ext A hA
  change ν.toMeasure.map indicatorCost A = Rounding.uniform.map (openMark (ν {0})) A
  rw [Measure.map_apply indicatorCost_measurable hA, Measure.map_apply (openMark_measurable _) hA]
  by_cases h₀ : 0 ∈ A <;> by_cases h₁ : 1 ∈ A
  · simp [Set.preimage, indicatorCost, openMark, apply_ite (fun x ↦ x ∈ A), h₀, h₁]
  · rw [show indicatorCost ⁻¹' A = {0} by ext x; by_cases hx : x = 0 <;>
      simp [indicatorCost, h₀, h₁, hx],
      show openMark (ν {0}) ⁻¹' A = Iic ((ν {0} : ℝ≥0) : ℝ) by ext x; by_cases hx : x ≤ (ν {0} : ℝ) <;>
        simp [openMark, h₀, h₁, hx], Rounding.uniform_le hp, hcoe]
  · rw [show indicatorCost ⁻¹' A = ({0} : Set ℝ≥0)ᶜ by ext x; by_cases hx : x = 0 <;>
      simp [indicatorCost, h₀, h₁, hx],
      show openMark (ν {0}) ⁻¹' A = (Iic ((ν {0} : ℝ≥0) : ℝ))ᶜ by
        ext x
        by_cases hx : x ≤ (ν {0} : ℝ) <;> simp [openMark, h₀, h₁, hx]
        exact lt_of_not_ge hx, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub measurableSet_Iic, Rounding.uniform_le hp, hcoe]
  · simp [Set.preimage, indicatorCost, openMark, apply_ite (fun x ↦ x ∈ A), h₀, h₁]

theorem percolation_probability (ν : ProbabilityMeasure ℝ≥0) :
    field ν infiniteCluster = theta (ν {0}) := by
  rw [theta_eq]
  refine Eq.trans ?_ ((field_law indicatorCost_measurable (indicatorCost_law ν)).measure_eq
    (p := fun w ↦ w ∈ infiniteCluster) infiniteCluster_measurable)
  change field ν _ = field ν {w | indicatorCost ∘ w ∈ infiniteCluster}
  congr 1
  ext w
  exact ⟨fun h ↦ infiniteCluster_mono h (fun e he ↦ by simp [indicatorCost, he]),
    fun h ↦ infiniteCluster_mono h (fun e he ↦ by simpa [indicatorCost] using he)⟩

end ProofAtlas.FPP.Lattice
