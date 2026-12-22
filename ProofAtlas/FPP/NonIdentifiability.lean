module

public import ProofAtlas.FPP.Sector
public import ProofAtlas.FPP.RayRadius
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# No finite list of observations determines a shape

Two smooth laws can give distinct limit shapes with identical radii in
any finite list of directions. On inequivalent directions no nonzero
polynomial vanishes on all radial data from this class of laws.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open Set
open scoped NNReal

variable {d : ℕ} {S : Fin d → ℝ} {ε : ℝ≥0}

private theorem smooth_box (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ ∀ y ∈ Icc a b,
      ∃ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) ∧
        ∀ i, gauge (limitShape ν) (diamondPoint (S i)) = y i := by
  obtain ⟨a,b,h,h'⟩ := radial_box (k := d+1) (by omega) hs hi (by omega) hε
  exact ⟨a,b,h,fun _ hy => (h' _ hy).2⟩

/-- Hold every listed coordinate fixed while varying the one new coordinate. -/
theorem smooth_agree (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hε : 0 < ε) :
    ∃ μ ν : AdmissibleLaw, SmoothDensity μ.val (1+ε) ∧ SmoothDensity ν.val (1+ε) ∧
      limitShape μ ≠ limitShape ν ∧
      ∀ i, lawTime μ (diamondPoint (S i)) = lawTime ν (diamondPoint (S i)) := by
  obtain ⟨s,hs',hne⟩ := (Icc_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finite
    (finite_range S)
  let T : Fin (d+1) → ℝ := Fin.cons s S
  have ht : ∀ i, T i ∈ Icc (0:ℝ) 1 := by
    intro i
    cases i using Fin.cases
    · exact hs'
    · exact hs _
  have ht' : Function.Injective T := Fin.cons_injective_iff.mpr ⟨hne,hi⟩
  obtain ⟨a,b,hab,hbox⟩ := smooth_box ht ht' hε
  have hab' : a ≤ b := fun i => (hab i).le
  let y := Function.update a 0 (b 0)
  have hy : y ∈ Icc a b := by
    constructor <;> intro i <;> by_cases h : i = 0 <;> simp [y,h,hab' i,hab' 0]
  obtain ⟨μ,hμ,he⟩ := hbox a ⟨le_rfl,hab'⟩
  obtain ⟨ν,hν,he'⟩ := hbox y hy
  refine ⟨μ,ν,hμ,hν,?_,?_⟩
  · intro heq
    have h := he 0
    rw [heq,he',show y 0 = b 0 from Function.update_self ..] at h
    exact (hab 0).ne h.symm
  intro i
  have hh := he i.succ
  have hh' := he' i.succ
  simp only [T,Fin.cons_succ,gauge_limitShape,y,Function.update_of_ne (Fin.succ_ne_zero i)]
    at hh hh'
  exact hh.trans hh'.symm

/-- Any finite list on the boundary of the unit square is allowed here,
including repetitions and equivalent directions. -/
theorem smooth_nonidentification (V : Fin d → Direction) (hε : 0 < ε) :
    ∃ μ ν : AdmissibleLaw, SmoothDensity μ.val (1+ε) ∧ SmoothDensity ν.val (1+ε) ∧
      limitShape μ ≠ limitShape ν ∧ ∀ i,
        ProofAtlas.FPP.radius (limitShape μ) (V i) = ProofAtlas.FPP.radius (limitShape ν) (V i) := by
  classical
  let A := (finite_range (sector ∘ V)).toFinset
  let T := A.orderEmbOfFin rfl
  have hr : range T = range (sector ∘ V) :=
    (Finset.range_orderEmbOfFin A rfl).trans (Finite.coe_toFinset _)
  have ht (i) : T i ∈ Icc (0:ℝ) 1 := by
    obtain ⟨r,he⟩ := (show T i ∈ range (sector ∘ V) by rw [← hr]; exact mem_range_self _)
    rw [← he]
    exact sector_mem _
  obtain ⟨μ,ν,hμ,hν,hne,he⟩ := smooth_agree ht T.injective hε
  refine ⟨μ,ν,hμ,hν,hne,fun i => sector_radius_eq ?_⟩
  obtain ⟨r,hr'⟩ := (show sector (V i) ∈ range T by rw [hr]; exact mem_range_self i)
  rw [← hr']
  exact he _

/-- The product argument works after any coordinatewise injection, in particular
after rescaling and taking reciprocals. -/
theorem smooth_polynomial_injective (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) (hε : 0 < ε) (φ : Fin d → ℝ → ℝ)
    (hφ : ∀ i, Function.Injective (φ i)) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => φ i (gauge (limitShape ν) (diamondPoint (S i)))) P = 0) :
    P = 0 := by
  obtain ⟨a,b,hab,hbox⟩ := smooth_box hs hi hε
  apply MvPolynomial.funext_set (fun i => φ i '' Icc (a i) (b i))
    (fun i => (Icc_infinite (hab i)).image (hφ i).injOn)
  intro x hx
  choose y hy he using mem_univ_pi.mp hx
  obtain ⟨ν,hν,hg⟩ := hbox y ⟨fun i => (hy i).1,fun i => (hy i).2⟩
  have hf : (fun i => φ i (gauge (limitShape ν) (diamondPoint (S i)))) = x :=
    funext fun i => by rw [hg,he]
  rw [map_zero,← hf]
  exact hp ν hν

theorem smooth_gauge_polynomial (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) (hε : 0 < ε) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => gauge (limitShape ν) (diamondPoint (S i))) P = 0) :
    P = 0 :=
  smooth_polynomial_injective hs hi hε (fun _ => id) (fun _ => Function.injective_id) hp

theorem smooth_rayRadius_polynomial (hs : ∀ i, S i ∈ Icc (0:ℝ) 1)
    (hi : Function.Injective S) (hε : 0 < ε) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => rayRadius ν (S i)) P = 0) :
    P = 0 := by
  apply smooth_polynomial_injective hs hi hε (fun _ => Inv.inv) (fun _ => inv_injective)
  intro ν hν
  simpa only [rayRadius_eq] using hp ν hν

theorem smooth_radius_polynomial (V : Fin d → Direction) (hi : Function.Injective (sector ∘ V))
    (hε : 0 < ε) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => ProofAtlas.FPP.radius (limitShape ν) (V i)) P = 0) :
    P = 0 := by
  apply smooth_polynomial_injective (fun i => sector_mem (V i)) hi hε
    (fun i x => ((1 + shortCoord (V i)) * x)⁻¹)
    (fun i => inv_injective.comp (mul_right_injective₀
      (show 1 + shortCoord (V i) ≠ 0 by linarith [shortCoord_nonneg (V i)])))
  intro ν hν
  simpa only [sector_radius,gauge_limitShape] using hp ν hν

end ProofAtlas.FPP.Lattice
