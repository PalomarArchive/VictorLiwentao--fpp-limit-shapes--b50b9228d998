module

public import ProofAtlas.FPP.StageGap
public import ProofAtlas.FPP.StageApprox
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Data.Rat.Encodable

/-! # Deterministic search for a new rational stage using finite certificates -/

@[expose] public section

namespace ProofAtlas.FPP.Exclusion

structure State where
  code : Code
  budget : ℚ
  ok : valid code 1
  room : reserve < cut code 1
  pos : 0 < budget

def Supply : Prop := ∀ (s : State) (k : ℕ), 0 < k →
  ∃ (Q : Code) (δ : ℚ) (Y : Fin (2*k) → ℚ × ℚ),
    Extends s.code Q s.budget ∧ 0 < δ ∧ Gap k (s.code ++ Q) δ Y

instance (P Q : Code) (ε : ℚ) : Decidable (Extends P Q ε) := by
  unfold Extends
  infer_instance

/-- Candidate extension, proposed new budget, directions, and mesh index. -/
abbrev Trial (k : ℕ) := Code × ℚ × (Fin (2*k) → ℚ × ℚ) × ℕ

def Eligible (s : State) (k : ℕ) (t : Trial k) : Prop :=
  Extends s.code t.1 s.budget ∧ 0 < t.2.1 ∧ t.2.1 ≤ s.budget / 2 ∧
    GapTest k (s.code ++ t.1) (16 * t.2.1) t.2.2.1 t.2.2.2

instance (s : State) (k : ℕ) : DecidablePred (Eligible s k) := by
  intro t
  unfold Eligible
  infer_instance

theorem eligible_exists (h : Supply) (s : State) (k : ℕ) (hk : 0 < k) :
    ∃ t : Trial k, Eligible s k t := by
  obtain ⟨Q,δ,Y,hQ,hδ,hg⟩ := h s k hk
  let b := min (s.budget/2) (δ/32)
  have hb : 0 < b := lt_min (half_pos s.pos) (by positivity)
  have hd : 16*b < δ := by
    linarith only [hδ,show b ≤ δ/32 from min_le_right _ _]
  obtain ⟨n,hn⟩ := gap_complete hk (valid_append s.ok hQ.1) hg hd
  exact ⟨(Q,b,Y,n),hQ,hb,min_le_left _ _,hn⟩

/-- Search the natural-number encodings in increasing order. The
geometric supply theorem is used solely to justify termination. -/
def next (h : Supply) (s : State) (k : ℕ) (hk : 0 < k) : State :=
  let t := Encodable.choose (eligible_exists h s k hk)
  have ht : Eligible s k t := Encodable.choose_spec (eligible_exists h s k hk)
  { code := s.code ++ t.1
    budget := t.2.1
    ok := valid_append s.ok ht.1.1
    room := by rw [cut_append]; exact ht.1.2.1
    pos := ht.2.1 }

theorem next_spec (h : Supply) (s : State) (k : ℕ) (hk : 0 < k) :
    ∃ Q : Code, Extends s.code Q s.budget ∧ (next h s k hk).code = s.code ++ Q ∧
      (next h s k hk).budget ≤ s.budget / 2 ∧
      ∃ Y, Gap k (next h s k hk).code (16 * (next h s k hk).budget) Y := by
  let t := Encodable.choose (eligible_exists h s k hk)
  have ht : Eligible s k t := Encodable.choose_spec (eligible_exists h s k hk)
  exact ⟨t.1,ht.1,rfl,ht.2.2.1,t.2.2.1,
    gap_sound hk (valid_append s.ok ht.1.1) ht.2.2.2⟩

end ProofAtlas.FPP.Exclusion
