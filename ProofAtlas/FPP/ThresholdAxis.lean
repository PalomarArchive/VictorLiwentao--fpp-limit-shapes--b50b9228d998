module

public import ProofAtlas.FPP.ContactLower

/-!
# A quantitative lower bound on the contact threshold

One strip of width one has a single possible endpoint on the eastern
boundary. Its expected right edge already rules out axial contact for
all probabilities below one.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice
namespace Oriented

def eastStep : Bond := s((0 : Vertex),((1,0) : Vertex))

theorem right_one (w : Environment) :
    right 1 0 w = if w eastStep = 1 then 1 else 0 := by
  have hu := right_le 1 0 w
  have hl := right_floor 1 0 w
  split
  · rename_i h
    have hr : Reach w 0 (1,0) := Reach.refl.step (by decide) (by decide) h
    have := reach_le_right (n := 1) 0 hr rfl le_rfl rfl
    change (1:ℤ) ≤ right 1 0 w at this
    omega
  rename_i h
  rcases right_attained 1 0 w with h' | ⟨x,y,hx,hx',hr,hy,hy'⟩
  · omega
  by_contra hh
  have hc := hr.coordinates
  have ex : x = 0 := by
    unfold time at hx hy
    exact Prod.ext (by simp; omega) (by simp; omega)
  have ey : y = (1,0) := by
    unfold time at hx hy
    exact Prod.ext (by simp; omega) (by simp; omega)
  subst x y
  cases hr with
  | @step z _ hz hd ht ho =>
    have ec := hz.coordinates
    have ez : z = 0 := by
      simp only [time,Prod.fst_zero,Prod.snd_zero] at ht ec
      exact Prod.ext (by simp; omega) (by simp; omega)
    subst z
    exact h ho

theorem expected_right_one {p : ℝ≥0} (hp : p ≤ 1) :
    (∫ w, rightScore 1 0 w ∂field (twoPoint p).val) = 2 * (p:ℝ) - 1 := by
  let S := {w : Environment | w eastStep = 1}
  have hm : MeasurableSet S := measurable_pi_apply _ (measurableSet_singleton _)
  have hs : field (twoPoint p).val S = ↑p := by
    rw [show S = {ω | Function.eval eastStep ω = 1} from rfl,
      (field_eval (twoPoint p).val eastStep).measure_eq (p := fun x => x = 1)
        (measurableSet_singleton _),← (hasLaw_twoWeight p).map_eq,
      show {x : ℝ≥0 | x = 1} = {1} from rfl,
      Measure.map_apply (measurable_twoWeight p) (measurableSet_singleton _)]
    rw [show twoWeight p ⁻¹' {1} = Iic (p:ℝ) by
      ext t; simp [twoWeight], Rounding.uniform_le hp]
  have he : rightScore 1 0 = fun w => S.indicator (fun _ => (2:ℝ)) w - 1 := by
    ext w
    by_cases hw : w eastStep = 1 <;> simp [rightScore,right_one,S,hw,indicator]
  rw [he, integral_sub ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm, integral_const, probReal_univ, one_smul,
    smul_eq_mul, Measure.real,hs,ENNReal.coe_toReal,mul_comm]

end Oriented

theorem contactThreshold_lower {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1+s)/2 ≤ (contactThreshold s : ℝ) := by
  have h := Oriented.contact_right_lower _ hs (contactThreshold_spec hs) 1 0
  rw [Oriented.expected_right_one (contactThreshold_le_one hs),Nat.cast_one] at h
  linarith

theorem contactThreshold_one : contactThreshold 1 = 1 := by
  have hs : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  apply (contactThreshold_le_one hs).antisymm
  rw [← NNReal.coe_le_coe,NNReal.coe_one]
  linarith [contactThreshold_lower hs]

end ProofAtlas.FPP.Lattice
