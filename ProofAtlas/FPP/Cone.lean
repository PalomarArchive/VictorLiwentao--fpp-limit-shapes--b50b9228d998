module

public import ProofAtlas.FPP.HighMesh
public import ProofAtlas.FPP.ForwardMesh
public import ProofAtlas.FPP.ColoredFailure
public import ProofAtlas.FPP.Peierls
public import ProofAtlas.FPP.StrictThreshold

/-!
# Strict separation of directional contact thresholds

The geometric applications of the percolation cone need an open range of
Bernoulli probabilities between any two distinct directions. We prove this
directly. Contacts force lower bounds on finite half-line speeds. At the
last contact a mesh of forward crossings persists at a slightly smaller
probability, with enough drift for any prescribed slower direction.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Oriented

theorem Mesh.alive_pos (d : Mesh) (ν : ProbabilityMeasure ℝ≥0) {H : ℕ}
    (hH : 2*((8*d.q+60)*d.n) ≤ H*d.k)
    (hf : field ν (d.Good 0)ᶜ ≤ contourRate ^ Fintype.card (Colors H)) :
    0 < field ν d.Alive := by
  apply peierls (field ν) (fun z => d.Good (d.center z))
  apply joint_failure _ _ (Mesh.paint H) contourRate_le
  · intro c
    apply d.good_indep ν (fun i : {x // Mesh.paint H x = c} => d.center i.val)
    intro i j hij
    exact d.separated hH (fun he => hij (Subtype.ext he)) (i.property.trans j.property.symm)
  intro z
  rw [d.good_shift]
  exact hf

/-- The block aspect ratio q and the number of colors are fixed before
the scale n is taken large. -/
theorem contact_below {p : ℝ≥0} {a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (h : RightLimit p b) :
    ∃ r : ℝ≥0, r < p ∧ lawTime (twoPoint r) (diamondPoint a) = 1 := by
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hc := ha.trans_lt hac
  obtain ⟨q,hq⟩ := exists_nat_gt ((4*a+c)/(c-a))
  have hs : a*(q+4:ℝ) < c*((q:ℝ)-1) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hac)).mp hq]
  have hq' : 1 < (q:ℝ) := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h')
    exact hs.not_ge (this.trans (by positivity))
  obtain ⟨H,hH⟩ := exists_nat_gt (2*(8*(q:ℝ)+60)/c)
  have hl : ∀ᶠ n : ℕ in atTop, 1/(b-c) ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,hn,d,hd,hk,he,r,hr,hg⟩ :=
    (hl.and (high_mesh hp (ha.trans_lt hab) hb h q
      (pos_iff_ne_zero.mpr (pow_ne_zero (Fintype.card (Colors H)) contourRate_pos.ne')))).exists
  have hcn : c*n ≤ (d.k:ℝ) := by
    rw [hk]
    linarith [Nat.lt_floor_add_one (b*n), (div_le_iff₀ (sub_pos.mpr hcb)).mp hn]
  have hsep : 2*((8*d.q+60)*d.n) ≤ H*d.k := by
    rw [he,hd]
    have hlo := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hH).le (Nat.cast_nonneg n)
    have hle : 2*((8*(q:ℝ)+60)*n) ≤ H*(d.k:ℝ) := by
      linarith only [hlo, mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg H)]
    exact_mod_cast hle
  refine ⟨r,hr,contact_of_longForward r (k := d.k) ha (hab.le.trans hb)
    ((d.alive_pos _ hsep hg.le).trans_le (measure_mono (Mesh.long_of_alive ?_)))⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hd ▸ d.hk.trans_le d.hkn)
  rw [Mesh.period, Mesh.drift, he, hd]
  push_cast
  linarith only [mul_lt_mul_of_pos_right hs hn',
    mul_le_mul_of_nonneg_right hcn (sub_nonneg.mpr hq'.le), Nat.cast_nonneg (α := ℝ) d.k]

end Oriented

/-- The threshold for contact at v(s) is strictly increasing on the
entire interval, including the diagonal and the horizontal axis. -/
theorem contactThreshold_strict : StrictMonoOn contactThreshold (Icc (0:ℝ) 1) :=
  contactThreshold_strict_of_below (fun hp ha hab hb h => Oriented.contact_below hp ha hab hb h)

end ProofAtlas.FPP.Lattice
