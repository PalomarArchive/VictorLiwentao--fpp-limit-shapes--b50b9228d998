module

public import ProofAtlas.FPP.Junction
public import ProofAtlas.FPP.Cells

/-! # Spacing the translated crossing events -/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Oriented.Mesh

variable (d : Mesh)

theorem center_zero : d.center 0 = 0 := by simp [center]

theorem center_east (z : Vertex) :
    d.center (z+(1,0)) = d.center z + d.step d.k := by
  simp [center, add_smul, add_right_comm]

theorem center_north (z : Vertex) :
    d.center (z+(0,1)) = d.center z + d.step (-d.k:ℤ) := by
  simp [center, add_smul, add_assoc]

theorem time_center (z : Vertex) : time (d.center z) = d.period * time z := by
  simp [center, time, step, period]
  ring

theorem center_first (z : Vertex) :
    (d.center z).1 = (4*d.n*(d.q+4:ℤ) + d.drift) * time z + d.k*(z.1-z.2) := by
  simp [center, time, step]
  ring

theorem center_second (z : Vertex) :
    (d.center z).2 = (4*d.n*(d.q+4:ℤ) - d.drift) * time z - d.k*(z.1-z.2) := by
  simp [center, time, step]
  ring

theorem period_lower : 2*(d.k:ℤ) ≤ d.period := by
  have h : (d.k:ℤ) ≤ d.n := by exact_mod_cast d.hkn
  unfold period
  nlinarith

def paint (H : ℕ) (z : Vertex) : Colors H := (tint H (time z), tint H z.1)

theorem tint_far {H : ℕ} {i j : ℤ} (ht : tint H i = tint H j) (hne : i ≠ j) :
    (H:ℤ) < |i-j| := by
  by_contra! h
  rw [abs_le] at h
  have he : (i,(0:ℤ)) ≠ (j,0) := by simp [hne]
  have hd := enlarged_disjoint (H := H) (by decide : 0 < (1:ℕ)) he
    (by simp [color,ht])
  have hi : (i,(0:ℤ)) ∈ enlarged H 1 (i,0) := by
    simp [enlarged,window]; omega
  exact Set.disjoint_left.mp hd hi (by simp [enlarged,window]; omega)

theorem separated {H : ℕ} (h : 2*((8*d.q+60)*d.n) ≤ H*d.k)
    {i j : Vertex} (hne : i ≠ j) (hc : paint H i = paint H j) :
    2*((8*d.q+60)*d.n) < radius (d.center i - d.center j) := by
  by_contra! hh
  have h₁ : |(d.center i).1 - (d.center j).1| ≤ (H:ℤ)*d.k := by
    have ht := (max_le_iff.mp (hh.trans h)).1
    simp only [Prod.fst_sub] at ht
    rw [abs_le]
    omega
  have h₂ : |(d.center i).2 - (d.center j).2| ≤ (H:ℤ)*d.k := by
    have ht := (max_le_iff.mp (hh.trans h)).2
    simp only [Prod.snd_sub] at ht
    rw [abs_le]
    omega
  have hk : (0:ℤ) < d.k := by exact_mod_cast d.hk
  have he : time i = time j := by
    by_contra ht
    have hf := tint_far (congrArg Prod.fst hc) ht
    have hb : |time (d.center i) - time (d.center j)| ≤ 2*((H:ℤ)*d.k) := by
      unfold time
      rw [abs_le] at h₁ h₂ ⊢
      omega
    rw [time_center, time_center, ← mul_sub, abs_mul,
      abs_of_nonneg (by linarith [d.period_lower] : 0 ≤ d.period)] at hb
    have hu := mul_le_mul_of_nonneg_right d.period_lower (abs_nonneg (time i-time j))
    linarith [mul_lt_mul_of_pos_left hf hk]
  have hf := tint_far (congrArg Prod.snd hc)
    (show i.1 ≠ j.1 from fun h' => hne (Prod.ext h' (by unfold time at he; omega)))
  rw [center_first, center_first, he, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos hk] at h₁
  have hx : |i.1-j.1| ≤ |(i.1-i.2)-(j.1-j.2)| := by
    rw [show i.1-i.2-(j.1-j.2) = 2*(i.1-j.1) by unfold time at he; omega,
      abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]
    linarith [abs_nonneg (i.1-j.1)]
  linarith [mul_lt_mul_of_pos_left (hf.trans_le hx) hk]

end ProofAtlas.FPP.Lattice.Oriented.Mesh
