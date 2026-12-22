module

public import ProofAtlas.FPP.Tube

/-! # Oriented paths inside windows, from right edge speed -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace ProofAtlas.FPP.Lattice.Oriented

variable {n k m : ℕ} {x y : Vertex} {w v : Environment}

/-- An integer window for the first coordinate of the half-line process at time
`8*n*i`. We need tighter windows for this process than for the tube itself. -/
def center (n k i : ℕ) : ℤ := (4*(n:ℤ)+4*k)*i

def lowerCorner (n k i : ℕ) : Vertex :=
  (center n k i - k, 8*n*i - (center n k i - k))

def Window (n k i : ℕ) (w : Environment) : Prop :=
  2 * |right (8*n*i) 0 w - center n k i| < (k:ℤ)

theorem window_measurable (n k i : ℕ) : MeasurableSet {w | Window n k i w} :=
  right_measurable (8*n*i) 0 (Set.to_countable {x : ℤ | 2 * |x - center n k i| < (k:ℤ)}).measurableSet

/-- The prefix half-line gives the upper constraint at each section. If the
path reached the lower corner or passed to its left, its remaining segment
would belong to the half-line starting there and end beyond its window. -/
theorem tube_of_windows (hm : 1 ≤ m)
    (h : ∀ i ≤ m, Window n k i w ∧ Window n k (m-i) (shift (lowerCorner n k i) w)) :
    Tube n k m w := by
  have hw := (h m le_rfl).1
  unfold Window at hw
  rw [abs_eq_max_neg] at hw
  rcases right_attained (8*n*m) 0 w with ht | ⟨x,y,hx,hx',hr,hy,hy'⟩
  · have hc : (k:ℤ) ≤ center n k m := by
      unfold center
      have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m by exact_mod_cast hm)
        (show (0:ℤ) ≤ 4*n+4*k by positivity)
      omega
    omega
  obtain ⟨f,_,hf,hs⟩ := hr.sections (n := n) (m := m) hx (by push_cast at hy; exact hy)
  refine ⟨f,fun i hi => ⟨(hf i hi).1,?_⟩,hs⟩
  obtain ⟨ht,hp,hq⟩ := hf i hi
  have hpre := reach_le_right (n := 8*n*i) 0 hp hx hx' (by push_cast; exact ht)
  obtain ⟨hu,hl⟩ := h i hi
  unfold Window at hu hl
  rw [abs_eq_max_neg] at hu hl
  change |(f i).1 - center n k i| ≤ (k:ℤ)
  rw [abs_le]
  refine ⟨?_,by omega⟩
  by_contra! hsmall
  have hleft : (f i - lowerCorner n k i).1 ≤ 0 := by
    simp only [lowerCorner,Prod.fst_sub]
    omega
  have hstart : time (f i - lowerCorner n k i) = 0 := by
    simp only [lowerCorner,time,Prod.fst_sub,Prod.snd_sub] at ht ⊢
    omega
  have hend : time (y - lowerCorner n k i) = ((8*n*(m-i):ℕ):ℤ) := by
    simp only [time,lowerCorner,Prod.fst_sub,Prod.snd_sub] at hy ⊢
    push_cast [Nat.cast_sub hi] at hy ⊢
    linear_combination hy
  have hsuf := reach_le_right 0 (hq.shifted _) hstart hleft hend
  rw [Prod.fst_sub,show (lowerCorner n k i).1 = center n k i - k from rfl] at hsuf
  rw [show center n k (m-i) = center n k m - center n k i by
    unfold center
    rw [Nat.cast_sub hi,mul_sub]] at hl
  omega

variable {p : ℝ≥0} {b : ℝ}

private def Likely (p : ℝ≥0) (P : ℕ → Environment → Prop) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n : ℕ in atTop, field (twoPoint p).val {w | ¬P n w} < δ

private theorem Likely.mono {P Q : ℕ → Environment → Prop} (hp : Likely p P)
    (h : ∀ n w, P n w → Q n w) : Likely p Q := by
  intro δ hd
  filter_upwards [hp δ hd] with n hn
  exact lt_of_le_of_lt (measure_mono (fun w hw h' => hw (h n w h'))) hn

private theorem Likely.and {P Q : ℕ → Environment → Prop} (hp : Likely p P) (hq : Likely p Q) :
    Likely p (fun n w => P n w ∧ Q n w) := by
  intro δ hd
  obtain ⟨η,hη,hδ⟩ := exists_between hd
  have hh := ENNReal.half_pos hη.ne'
  filter_upwards [hp _ hh,hq _ hh] with n hn hn'
  refine lt_of_le_of_lt ?_ hδ
  refine (measure_mono (t := {w | ¬ P n w} ∪ {w | ¬ Q n w}) ?_).trans ?_
  · intro w hw
    exact or_iff_not_imp_left.mpr (fun a b => hw ⟨not_not.mp a,b⟩)
  exact (measure_union_le _ _).trans ((add_le_add hn.le hn'.le).trans_eq (ENNReal.add_halves η))

private theorem likely_forall (P : ℕ → ℕ → Environment → Prop)
    (h : ∀ i, Likely p (P i)) (m : ℕ) :
    Likely p (fun n w => ∀ i ≤ m, P i n w) := by
  induction m with
  | zero =>
    exact (h 0).mono fun n w hw i hi => by rwa [show i = 0 by omega]
  | succ m ih =>
    refine (ih.and (h (m+1))).mono fun n w hw i hi => ?_
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hw.2
    exact hw.1 i (by omega)

private theorem likely_window (h : RightLimit p b) (hb : 0 < b) (i : ℕ) :
    Likely p (fun n => Window n ⌊b*n⌋₊ i) := by
  intro δ hd
  have hn : ∀ᶠ n : ℕ in atTop, 16 * ((i:ℝ) + 1) ≤ b*n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (16 * ((i:ℝ) + 1) / b))] with n hn
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp hn
  by_cases hi : i = 0
  · subst i
    filter_upwards [hn] with n hn
    have hk : 0 < ⌊b*n⌋₊ := Nat.floor_pos.mpr (by push_cast at hn; linarith)
    have hw : ∀ w, Window n ⌊b*n⌋₊ 0 w := by
      intro w
      have he : right 0 0 w = 0 := by
        have := right_le 0 0 w
        have := right_floor 0 0 w
        omega
      simpa [Window,center,he] using hk
    simpa [hw] using hd
  have hI : 0 < (i : ℝ) := by positivity
  let ε := b / (16 * i)
  have hε : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun n : ℕ => 8*n*i) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro n
    exact (show n ≤ 8*n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  filter_upwards [hn,ht.eventually (h ε hε δ hd)] with n hn hbad
  refine lt_of_le_of_lt (measure_mono ?_) hbad
  intro w hw
  change ε * ((8*n*i:ℕ):ℝ) ≤ |rightScore (8*n*i) 0 w - b * ((8*n*i:ℕ):ℝ)|
  by_contra! hclose
  apply hw
  let k := ⌊b*n⌋₊
  have he : ε * (8 * (n:ℝ) * i) = b*n/2 := by
    unfold ε
    field_simp
    ring
  have hk : (k:ℝ) ≤ b*n := Nat.floor_le (by positivity)
  have hk' : b*n < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ := mul_le_mul_of_nonneg_right hk hI.le
  have h₂ := mul_lt_mul_of_pos_right hk' hI
  unfold rightScore at hclose
  push_cast at hclose
  rw [he,abs_lt] at hclose
  have hfin : 2 * |(right (8*n*i) 0 w:ℝ) - (4*(n:ℝ)+4*k)*i| < (k:ℝ) := by
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_lt]
    constructor <;> linarith
  unfold Window center
  exact_mod_cast hfin

private theorem likely_shifted_window (h : RightLimit p b) (hb : 0 < b)
    (i : ℕ) (s : ℕ → Vertex) :
    Likely p (fun n w => Window n ⌊b*n⌋₊ i (shift (s n) w)) := by
  intro δ hd
  filter_upwards [likely_window h hb i δ hd] with n hn
  exact lt_of_eq_of_lt ((shift_measurePreserving (twoPoint p).val (s n)).measure_preimage
    (window_measurable n ⌊b*n⌋₊ i).compl.nullMeasurableSet) hn

/-- Tightness of the rightmost process from the half-line gives a long
open oriented path in prescribed windows at every one of finitely many
fixed times, with probability tending to one. -/
theorem high_tube (h : RightLimit p b) (hb : 0 < b) (_hb' : b ≤ 1)
    {m : ℕ} (hm : 3 ≤ m) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, field (twoPoint p).val {w | ¬Tube n ⌊b*n⌋₊ m w} < δ := by
  have hp := likely_forall (fun i n w => Window n ⌊b*n⌋₊ i w ∧
      Window n ⌊b*n⌋₊ (m-i) (shift (lowerCorner n ⌊b*n⌋₊ i) w))
    (fun i => (likely_window h hb i).and (likely_shifted_window h hb (m-i) _)) m
  exact (hp.mono (Q := fun n => Tube n ⌊b*n⌋₊ m)
    (fun _ _ => tube_of_windows (by omega))) δ hd

end ProofAtlas.FPP.Lattice.Oriented
