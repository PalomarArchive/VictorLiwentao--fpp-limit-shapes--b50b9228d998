module

public import ProofAtlas.FPP.Polar
public import ProofAtlas.FPP.StagePolygon

/-!
# Rational breakpoints for one side of the square

The upper envelope of finitely many affine functions dominates a given
affine function up to a fixed error on the whole side iff it does at the
corners and at pairwise intersections. Neither convex hull needs to have
positive area.
-/

@[expose] public section
open Set
namespace ProofAtlas.FPP.Lattice.PolyEval

abbrev Line := ℚ × ℚ

def atRat (p : Line) (t : ℚ) := p.1 * t + p.2

noncomputable def atReal (p : Line) (t : ℝ) := (p.1:ℝ) * t + p.2

@[simp] theorem cast_atRat (p : Line) (t : ℚ) :
    (atRat p t : ℝ) = atReal p t := by simp [atRat,atReal]

def meet (p q : Line) : ℚ := (p.2-q.2)/(q.1-p.1)

def cuts (V : Finset Line) : Finset ℚ :=
  insert (-1) (insert 1 (((V ×ˢ V).image (fun pq => meet pq.1 pq.2)).filter
    fun u => -1 ≤ u ∧ u ≤ 1))

theorem cut_mem {V : Finset Line} {u : ℚ} (hu : u ∈ cuts V) : (u:ℝ) ∈ Icc (-1:ℝ) 1 := by
  simp only [cuts, Finset.mem_insert, Finset.mem_filter] at hu
  rcases hu with rfl|rfl|⟨_,h₁,h₂⟩
  · norm_num
  · norm_num
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem meet_cut {V : Finset Line} {p q : Line} (hp : p ∈ V) (hq : q ∈ V)
    (h : (meet p q:ℝ) ∈ Icc (-1:ℝ) 1) : meet p q ∈ cuts V := by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩,
      ?_,?_⟩))
  · exact_mod_cast h.1
  · exact_mod_cast h.2

private theorem between {p q : Line} {x y : ℝ} (h : x < y)
    (hx : atReal q x < atReal p x) (hy : atReal p y < atReal q y) :
    x < (meet p q:ℝ) ∧ (meet p q:ℝ) < y := by
  unfold atReal at hx hy
  have hp : 0 < (q.1:ℝ) - p.1 := by
    by_contra! hp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr h.le)]
  simp only [meet,Rat.cast_div,Rat.cast_sub]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

private theorem neighbor {V : Finset Line} (hV : V.Nonempty)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    ∃ l ∈ cuts V, ∃ r ∈ cuts V, (l:ℝ) ≤ t ∧ t ≤ (r:ℝ) ∧
      ∃ p ∈ V, ∀ q ∈ V, atReal q l ≤ atReal p l ∧ atReal q r ≤ atReal p r := by
  let L := (cuts V).filter fun u : ℚ => (u:ℝ) ≤ t
  let R := (cuts V).filter fun u : ℚ => t ≤ (u:ℝ)
  have hL : L.Nonempty := ⟨-1,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self ..,by simpa using ht.1⟩⟩
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),by simpa using ht.2⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  obtain ⟨hl,hl'⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp (R.min'_mem hR)
  change (l:ℝ) ≤ t at hl'
  change t ≤ (r:ℝ) at hr'
  have gap (u : ℚ) (hu : u ∈ cuts V) (hlu : (l:ℝ) < u) (hur : (u:ℝ) < r) : False := by
    rcases le_total (u:ℝ) t with h|h
    · exact hlu.not_ge (Rat.cast_le.mpr (L.le_max' u (Finset.mem_filter.mpr ⟨hu,h⟩)))
    · exact hur.not_ge (Rat.cast_le.mpr (R.min'_le u (Finset.mem_filter.mpr ⟨hu,h⟩)))
  let m := ((l:ℝ)+r)/2
  obtain ⟨p,hp,hmax⟩ := V.exists_max_image (fun p => atReal p m) hV
  refine ⟨l,hl,r,hr,hl',hr',p,hp,?_⟩
  intro q hq
  have hmid : atReal q m ≤ atReal p m := hmax _ hq
  have hc : atReal q l + atReal q r ≤ atReal p l + atReal p r := by
    unfold m at hmid
    unfold atReal at *
    linarith
  rcases eq_or_lt_of_le (hl'.trans hr') with he|hlt
  · rw [he] at hc ⊢
    constructor <;> linarith
  have hu {u : ℚ} (h : (l:ℝ) < u ∧ (u:ℝ) < r) : (u:ℝ) ∈ Icc (-1:ℝ) 1 :=
    ⟨(cut_mem hl).1.trans h.1.le, h.2.le.trans (cut_mem hr).2⟩
  constructor
  · by_contra! h
    have he := between hlt h (show atReal q r < atReal p r by linarith)
    exact gap _ (meet_cut hq hp (hu he)) he.1 he.2
  · by_contra! h
    have he := between hlt (show atReal q l < atReal p l by linarith) h
    exact gap _ (meet_cut hp hq (hu he)) he.1 he.2

theorem envelope {V : Finset Line} (hV : V.Nonempty)
    (a : Line) {e : ℝ} (h : ∀ u ∈ cuts V, ∃ p ∈ V, atReal a u ≤ atReal p u + e)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : ∃ p ∈ V, atReal a t ≤ atReal p t + e := by
  obtain ⟨l,hl,r,hr,hl',hr',p,hp,hb⟩ := neighbor hV ht
  obtain ⟨q,hq,ha⟩ := h l hl
  obtain ⟨v,hv,hc⟩ := h r hr
  refine ⟨p,hp,?_⟩
  have h₁ := ha.trans (add_le_add_left (hb q hq).1 e)
  have h₂ := hc.trans (add_le_add_left (hb v hv).2 e)
  unfold atReal at *
  rcases le_total (a.1:ℝ) p.1 with hs|hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr')]

end ProofAtlas.FPP.Lattice.PolyEval
