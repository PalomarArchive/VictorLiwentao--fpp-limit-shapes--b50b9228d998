module

public import ProofAtlas.FPP.CutLines

/-! # Computing maxima of support differences over the sup unit sphere -/

@[expose] public section
open Set ProofAtlas.FPP.Exclusion
namespace ProofAtlas.FPP.Lattice.PolyEval
open Atoms

abbrev Side := Bool × Bool

def line (s : Side) (p : ℚ × ℚ) : Line :=
  let q := if s.1 then p else p.swap
  (q.1, if s.2 then q.2 else -q.2)

noncomputable def point (s : Side) (t : ℝ) : Plane :=
  let p := (t, if s.2 then (1:ℝ) else -1)
  if s.1 then p else p.swap

theorem on_side (s : Side) (p : ℚ × ℚ) (t : ℝ) :
    atReal (line s p) t = coord (castPoint p) (point s t) := by
  rcases s with ⟨b,c⟩
  cases b <;> cases c <;> simp [atReal,line,coord_apply,castPoint,point,add_comm]

theorem point_norm (s : Side) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : ‖point s t‖ = 1 := by
  have hu : |t| ≤ 1 := abs_le.mpr ht
  rcases s with ⟨b,c⟩
  cases b <;> cases c <;> simp [point,Prod.norm_def,Real.norm_eq_abs,max_eq_right hu,max_eq_left hu]

theorem exists_side (x : Direction) : ∃ s, ∃ t ∈ Icc (-1:ℝ) 1, point s t = x.val := by
  rcases x with ⟨⟨a,b⟩,h⟩
  change ‖(a,b)‖ = 1 at h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  change max |a| |b| = 1 at h
  have ha := abs_le.mp ((le_max_left _ _).trans h.le)
  have hb := abs_le.mp ((le_max_right _ _).trans h.le)
  rcases le_total |a| |b| with h' | h'
  · rw [max_eq_right h',abs_eq_max_neg] at h
    by_cases he : b = 1
    · subst b; exact ⟨(true,true),a,ha,rfl⟩
    have e : b = -1 := by rw [max_def] at h; split at h <;> grind
    subst b; exact ⟨(true,false),a,ha,rfl⟩
  rw [max_eq_left h',abs_eq_max_neg] at h
  by_cases he : a = 1
  · subst a; exact ⟨(false,true),b,hb,rfl⟩
  have e : a = -1 := by rw [max_def] at h; split at h <;> grind
  subst a; exact ⟨(false,false),b,hb,rfl⟩

variable {A B : Finset (ℚ × ℚ)}

theorem vertex {p : ℚ × ℚ} (h : p ∈ A) : castPoint p ∈ rationalHull A :=
  subset_convexHull ℝ _ (mem_image_of_mem _ (show p ∈ (A : Set _) from h))

theorem max_vertex (ha : A.Nonempty) (x : Plane) :
    ∃ p ∈ A, ∀ a ∈ rationalHull A, coord a x ≤ coord (castPoint p) x := by
  obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun q => coord (castPoint q) x) ha
  refine ⟨p,hp,fun a h => ?_⟩
  rw [coord_comm]
  refine convexHull_min ?_ (convex_halfSpace_le (coord x).isLinear _) h
  rintro _ ⟨q,hq,rfl⟩
  change coord x (castPoint q) ≤ _
  rw [coord_comm]
  exact hm q hq

def sideGap (A B : Finset (ℚ × ℚ)) (ha : A.Nonempty) (hb : B.Nonempty) (s : Side) : ℚ :=
  A.sup' ha fun a =>
    (cuts (B.image (line s))).sup' (Finset.insert_nonempty ..) fun u =>
      B.inf' hb fun b => atRat (line s a) u - atRat (line s b) u

def direct (A B : Finset (ℚ × ℚ)) (ha : A.Nonempty) (hb : B.Nonempty) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (sideGap A B ha hb)

def Supported (A B : Set Plane) (e : ℝ) : Prop :=
  ∀ x : Direction, ∀ a ∈ A, ∃ b ∈ B, coord a x.val ≤ coord b x.val + e

theorem direct_le (ha : A.Nonempty) (hb : B.Nonempty) {e : ℝ} :
    (direct A B ha hb:ℝ) ≤ e ↔ Supported (rationalHull A) (rationalHull B) e := by
  constructor
  · intro h x a hA
    obtain ⟨s,t,ht,hs⟩ := exists_side x
    obtain ⟨p,hp,hmax⟩ := max_vertex ha x.val
    have hcut : ∀ u ∈ cuts (B.image (line s)),
        ∃ q ∈ B.image (line s), atReal (line s p) u ≤ atReal q u + e := by
      intro u hu
      let f := fun b => atRat (line s p) u - atRat (line s b) u
      obtain ⟨b,hb',he⟩ := Finset.exists_mem_eq_inf' hb f
      have hf : f b ≤ direct A B ha hb := by
        rw [← he]
        exact (Finset.le_sup' (fun v => B.inf' hb
          fun z => atRat (line s p) v - atRat (line s z) v) hu).trans
          ((Finset.le_sup' (fun a => (cuts (B.image (line s))).sup'
            (Finset.insert_nonempty ..) fun v => B.inf' hb
              fun z => atRat (line s a) v - atRat (line s z) v) hp).trans
            (Finset.le_sup' (sideGap A B ha hb) (Finset.mem_univ s)))
      refine ⟨_,Finset.mem_image_of_mem (line s) hb',?_⟩
      have hh := (Rat.cast_le (K:=ℝ) |>.mpr hf).trans h
      simp only [f,Rat.cast_sub,cast_atRat] at hh
      linarith
    obtain ⟨q,hq,he⟩ := envelope (hb.image (line s)) _ hcut ht
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hq
    rw [on_side,on_side,hs] at he
    exact ⟨_, vertex hb', (hmax _ hA).trans he⟩
  intro h
  obtain ⟨s,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (sideGap A B ha hb)
  unfold direct
  rw [he,sideGap]
  obtain ⟨a,ha',he⟩ := Finset.exists_mem_eq_sup' ha
    (fun a => (cuts (B.image (line s))).sup' (Finset.insert_nonempty ..) fun u =>
      B.inf' hb fun b => atRat (line s a) u - atRat (line s b) u)
  rw [he]
  obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_sup'
    (show (cuts (B.image (line s))).Nonempty from Finset.insert_nonempty ..)
    (fun u => B.inf' hb fun b => atRat (line s a) u - atRat (line s b) u)
  rw [he]
  obtain ⟨y,hy,hY⟩ := h ⟨point s u,point_norm s (cut_mem hu)⟩ _ (vertex ha')
  obtain ⟨b,hb',hmax⟩ := max_vertex hb (point s u)
  refine (Rat.cast_le.mpr (Finset.inf'_le
    (fun b => atRat (line s a) u - atRat (line s b) u) hb')).trans ?_
  rw [Rat.cast_sub,cast_atRat,cast_atRat,on_side,on_side]
  exact sub_le_iff_le_add'.mpr (hY.trans (add_le_add_left (hmax y hy) e))

end ProofAtlas.FPP.Lattice.PolyEval
