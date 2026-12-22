module

public import ProofAtlas.FPP.AvoidingCube
public import ProofAtlas.FPP.Sector

/-!
# Exact finite agreement with a Hilbert cube of shapes having no finite law

Arbitrary directions are reduced by lattice symmetries. Only distinct
nondiagonal directions enter the finite prefix. For every member of
the resulting Hilbert cube, each longer prefix separately admits a
finite match.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ProofAtlas.FPP.Lattice
namespace ProofAtlas.FPP.Interpolation

theorem extend_list (U : Finset ℝ) (hU : ∀ x ∈ U, x ∈ Ioc (0:ℝ) 1) :
    ∃ S : Samples unit, Tendsto S.s atTop (𝓝 0) ∧
      ∀ x ∈ U, ∃ i < U.card, S.s i = x := by
  let W := insert (1:ℝ) U
  have hw : W.Nonempty := Finset.insert_nonempty ..
  let a := W.min' hw
  have ha : 0 < a := by
    have h := W.min'_mem hw
    rcases Finset.mem_insert.mp h with h | h
    · unfold a; rw [h]; exact zero_lt_one
    exact (hU _ h).1
  have ha1 : a ≤ 1 := W.min'_le _ (Finset.mem_insert_self ..)
  have hal (x : ℝ) (hx : x ∈ U) : a ≤ x := W.min'_le _ (Finset.mem_insert_of_mem hx)
  let f := U.orderEmbOfFin rfl
  have hr : range f = U := Finset.range_orderEmbOfFin U rfl
  have hf (i) : f i ∈ U := show f i ∈ (U : Set ℝ) from hr ▸ mem_range_self i
  let s := fun i : ℕ ↦ if h : i < U.card then f (Fin.rev ⟨i,h⟩) else a / ((i:ℝ)+1)
  have hs (i : ℕ) : s i ∈ Icc (0:ℝ) 1 := by
    unfold s
    split
    · exact Ioc_subset_Icc_self (hU _ (hf _))
    · exact ⟨by positivity,div_le_one_of_le₀ (ha1.trans (by simp)) (by positivity)⟩
  have hm : StrictAnti s := by
    apply strictAnti_nat_of_succ_lt
    intro i
    by_cases h : i+1 < U.card
    · simp only [s,h,show i < U.card by omega,↓reduceDIte]
      apply f.strictMono
      exact Fin.rev_lt_rev.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have he : s (i+1) = a / (((i+1 : ℕ) : ℝ)+1) := by simp [s,h]
    rw [he]
    by_cases hi : i < U.card
    · have hv : 1 < (((i+1:ℕ):ℝ)+1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
      exact (div_lt_self ha hv).trans_le (by simp only [s,hi,↓reduceDIte]; exact hal _ (hf _))
    · simp only [s,hi,↓reduceDIte]
      exact div_lt_div_of_pos_left ha (by positivity) (by push_cast; linarith)
  have ht : Tendsto s atTop (𝓝 0) := by
    have h : Tendsto (fun i : ℕ ↦ (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun i : ℕ ↦ a / ((i:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
    refine ht'.congr' ?_
    filter_upwards [eventually_ge_atTop U.card] with i hi
    simp [s,hi.not_gt]
  refine ⟨samplesOf s hs hm (contactThreshold_le_one (hs 0)),ht,fun x hx ↦ ?_⟩
  obtain ⟨i,hi⟩ := (show x ∈ range f from hr.symm ▸ hx)
  exact ⟨i.rev,i.rev.isLt,by change s i.rev = x; unfold s; rw [dite_eq_left i.rev.isLt]; simpa only [Fin.eta,Fin.rev_rev] using hi⟩

variable {ε : ℝ}

theorem Samples.separate (S : Samples unit) (ht : Tendsto S.s atTop (𝓝 0))
    (hε : 0 < ε) (m : ℕ) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val (m+1) ∧ Window μ ε ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧ NoFiniteLaw (limitShape (ν y)) ∧
          lawTime μ (diamondPoint 0) = lawTime (ν y) (diamondPoint 0) ∧
          (∀ i < m, lawTime μ (diamondPoint (S.s i)) = lawTime (ν y) (diamondPoint (S.s i))) ∧
          ∀ n : ℕ, ∃ ρ : AdmissibleLaw, FewAtoms ρ.val (n+1) ∧ Window ρ ε ∧
            ∀ i < n, lawTime ρ (diamondPoint (S.s i)) = lawTime (ν y) (diamondPoint (S.s i)) := by
  obtain ⟨T⟩ := S.regular.scales hε
  obtain ⟨g,hg,he,hc,hi⟩ := S.realize T ht
  let z : Data T.lo T.hi := fun i ↦ ⟨T.lo i,le_rfl,(T.intervals i).2.1.le⟩
  obtain ⟨μ,hμ,hμ',h0,hm⟩ := S.match_prefix T z m
  obtain ⟨f,hf,hfix,hn⟩ := avoiding_cube (fun i ↦ (T.intervals i).2.1) m z (diamondPoint ∘ S.s)
  let ν y := edgeLaw (S.full T.τ (g (f y)).val)
  have hv (y i) : lawTime (ν y) (diamondPoint (S.s i)) = (f y i).val := he (f y) i
  refine ⟨μ,hμ,hμ',ν,?_,hi.comp hf,fun y ↦ ⟨?_,?_,?_,?_,?_⟩⟩
  · exact ((S.full_law_continuous T.pos T.summable).mono cube_le).domRestrict.comp
      (hg.comp hf.continuous)
  · have hb := cube_le (g (f y)).property
    have hu (t : ℝ) : S.full T.τ (g (f y)).val t ≤ 1+ε :=
      (S.full_range T.pos T.summable hb t).2.trans
        (add_le_add_right (lt_min_iff.mp T.total).2.le _)
    filter_upwards [(S.full_bounded T.pos T.summable hb).support hu] with x hx
    exact ⟨by exact_mod_cast hx.1,(NNReal.coe_le_coe.mpr hx.2).trans_eq
      (Real.coe_toNNReal _ (by positivity))⟩
  · apply hn y
    intro i
    rw [gauge_limitShape]
    exact hv y i
  · exact h0.trans ((hc (f y) 0 ⟨le_rfl,zero_le_one⟩).mpr le_rfl).symm
  · intro i h
    rw [hm i h,hv,hfix y i h]
  · intro n
    obtain ⟨ρ,hρ,hρ',_,hρ''⟩ := S.match_prefix T (f y) n
    exact ⟨ρ,hρ,hρ',fun i hi ↦ (hρ'' i hi).trans (hv _ _).symm⟩

/-- Corollary 8.1, for an arbitrary finite set of directions in the plane.
The finite match has at most one more atom than there are distinct
nondiagonal directions modulo symmetry. -/
theorem finite_agreement {D : Set Direction} (hD : D.Finite) (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧ NoFiniteLaw (limitShape (ν y)) ∧
          ∀ v ∈ D, ProofAtlas.FPP.radius (limitShape μ) v =
            ProofAtlas.FPP.radius (limitShape (ν y)) v := by
  classical
  let U := sector '' D \ {0}
  have hu : U.Finite := (hD.image sector).sdiff
  have hp : ∀ x ∈ hu.toFinset, x ∈ Ioc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨⟨v,_,rfl⟩,hn⟩ := hu.mem_toFinset.mp hx
    exact ⟨lt_of_le_of_ne (sector_mem v).1 (Ne.symm hn),(sector_mem v).2⟩
  obtain ⟨S,ht,hs⟩ := extend_list hu.toFinset hp
  obtain ⟨μ,hμ,hμ',ν,hν,hi,h⟩ := S.separate ht hε hu.toFinset.card
  rw [← ncard_coe_finset,hu.coe_toFinset] at hμ
  refine ⟨μ,hμ,hμ',ν,hν,hi,fun y ↦ ⟨(h y).1,(h y).2.1,?_⟩⟩
  intro v hv
  apply sector_radius_eq
  by_cases h0 : sector v = 0
  · rw [h0]; exact (h y).2.2.1
  obtain ⟨i,hj,he⟩ := hs _ (hu.mem_toFinset.mpr ⟨⟨v,hv,rfl⟩,h0⟩)
  rw [← he]
  exact (h y).2.2.2.1 i hj

end ProofAtlas.FPP.Interpolation
