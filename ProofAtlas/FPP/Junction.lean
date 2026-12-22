module

public import ProofAtlas.FPP.Tube
public import ProofAtlas.FPP.Strip

/-!
# Connecting oriented crossings on a coarse square lattice

One tick lasts 8n steps. In each good block a reflected path serves as a
junction. The incoming positive crossing meets it during its first tick,
and the outgoing one during its third. Thus the intersection points are
in the right order. The same outgoing path works for either successor.
-/

@[expose] public noncomputable section
namespace ProofAtlas.FPP.Lattice.Oriented
open MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem Reach.unshift {o x y : Vertex} {w : Environment} (h : Reach (shift o w) x y) :
    Reach w (o+x) (o+y) := by
  induction h with
  | refl => exact .refl
  | step _ hd ht ho ih =>
    apply ih.step
    · simp only [taxicab, Prod.fst_add, Prod.snd_add] at hd ⊢
      omega
    · simp only [time, Prod.fst_add, Prod.snd_add] at ht ⊢
      omega
    exact ho

theorem time_add (x y : Vertex) : time (x+y) = time x + time y := by
  simp only [time, Prod.fst_add, Prod.snd_add]
  ring

/-- q+4 ticks between neighboring centers, k close to b*n. -/
structure Mesh where
  n : ℕ
  k : ℕ
  q : ℕ
  hk : 0 < k
  hkn : k ≤ n

namespace Mesh
variable (d : Mesh)

def period : ℤ := 8*d.n*(d.q+4:ℤ)
def drift : ℤ := (4*d.k:ℤ)*d.q
def step (s : ℤ) : Vertex :=
  let a := (4*d.n:ℤ)*(d.q+4:ℤ)
  (a + d.drift + s, a - d.drift - s)

def center (z : Vertex) : Vertex :=
  z.1 • d.step d.k + z.2 • d.step (-d.k:ℤ)

def launch : Vertex := (8*(d.n:ℤ)-12*d.k, 8*(d.n:ℤ)+12*d.k)

def Good (o : Vertex) : Set Environment :=
  {w | Tube d.n d.k 3 (reflect (shift o w)) ∧
    Tube d.n d.k (d.q+3) (shift (o+d.launch) w)}

def Left (w : Environment) (o : Vertex) (f : ℕ → Vertex) : Prop :=
  (∀ i : ℕ, i ≤ 3 → time (f i) = time o + 8*(d.n:ℤ)*i ∧
    |(f i).1 - (o.1 + (4*(d.n:ℤ)-4*d.k)*i)| ≤ (d.k:ℤ)) ∧
  (∀ i : ℕ, i < 3 → Reach w (f i) (f (i+1)))

def Right (w : Environment) (o : Vertex) (g : ℕ → Vertex) : Prop :=
  (∀ i : ℕ, i ≤ d.q+3 → time (g i) = time o + 8*(d.n:ℤ)*((i:ℤ)+2) ∧
    |(g i).1 - (o.1 + (8*(d.n:ℤ)-12*d.k) + (4*(d.n:ℤ)+4*d.k)*i)| ≤ (d.k:ℤ)) ∧
  (∀ i : ℕ, i < d.q+3 → Reach w (g i) (g (i+1)))

def Ready (w : Environment) (o : Vertex) : Prop :=
  ∀ f, d.Left w o f → ∃ a : Vertex, time a = 0 ∧ |a.1| ≤ (d.k:ℤ) ∧ Reach w a (f 1)

variable {d} {w : Environment} {o : Vertex} {f g : ℕ → Vertex}

theorem exists_left (h : w ∈ d.Good o) : ∃ f, d.Left w o f := by
  obtain ⟨l,hl,hp⟩ := h.1
  refine ⟨fun i => o + (l i).swap, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨ht,hx⟩ := hl i hi
    rw [time_add, time_swap, ht]
    refine ⟨rfl,?_⟩
    simp only [Prod.fst_add, Prod.fst_swap]
    unfold time at ht
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  · have h' := (hp i hi).reflect
    rw [reflect_reflect] at h'
    exact h'.unshift

theorem exists_right (h : w ∈ d.Good o) : ∃ g, d.Right w o g := by
  obtain ⟨l,hl,hp⟩ := h.2
  refine ⟨fun i => (o+d.launch) + l i, fun i hi => ?_, fun i hi => (hp i hi).unshift⟩
  obtain ⟨ht,hx⟩ := hl i hi
  rw [time_add, time_add, ht]
  refine ⟨?_,?_⟩
  · simp only [time, launch]
    ring
  simp only [Prod.fst_add, launch, add_sub_add_left_eq_sub]
  exact hx

theorem start (d : Mesh) (w : Environment) : d.Ready w 0 := by
  intro l hl
  obtain ⟨ht,hx⟩ := hl.1 0 (by decide)
  refine ⟨l 0,?_,?_,hl.2 0 (by decide)⟩
  · simpa [time] using ht
  simpa using hx

theorem Right.middle (h : d.Right w o g) : Reach w (g 1) (g (d.q+2)) := by
  suffices ∀ i : ℕ, i ≤ d.q + 1 → Reach w (g 1) (g (i+1)) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact .refl
  | succ i ih => exact (ih (by omega)).trans (h.2 (i+1) (by omega))

theorem outgoing (hl : d.Left w o f) (hr : d.Right w o g) :
    Reach w (f 1) (g 1) := by
  obtain ⟨ha,ha'⟩ := hl.1 2 (by decide)
  obtain ⟨hb,hb'⟩ := hl.1 3 (by decide)
  obtain ⟨hc,hc'⟩ := hr.1 0 (by omega)
  obtain ⟨hd,hd'⟩ := hr.1 1 (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, abs_le] at ha ha' hb hb' hc hc' hd hd'
  apply (hl.2 1 (by decide)).trans
  exact ((hr.2 0 (by omega)).intersect (hl.2 2 (by decide))
    (by linarith) (by linarith) (by linarith) (by linarith)).2

theorem incoming {s : ℤ} (hs : |s| ≤ (d.k:ℤ))
    (hr : d.Right w o g) (hl : d.Left w (o+d.step s) f) :
    Reach w (g (d.q+2)) (f 1) := by
  obtain ⟨ha,ha'⟩ := hl.1 0 (by decide)
  obtain ⟨hb,hb'⟩ := hl.1 1 (by decide)
  obtain ⟨hc,hc'⟩ := hr.1 (d.q+2) (by omega)
  obtain ⟨hd,hd'⟩ := hr.1 (d.q+3) (by omega)
  rw [abs_le] at hs
  simp only [time, Prod.fst_add, Prod.snd_add, step, drift,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, abs_le] at ha ha' hb hb' hc hc' hd hd'
  exact ((hr.2 (d.q+2) (by omega)).intersect (hl.2 0 (by decide))
    (by unfold time; linarith) (by unfold time; linarith) (by linarith) (by linarith)).1

theorem advance (h : d.Ready w o) (hg : w ∈ d.Good o) {s : ℤ} (hs : |s| ≤ (d.k:ℤ)) :
    d.Ready w (o + d.step s) := by
  obtain ⟨l,hl⟩ := exists_left hg
  obtain ⟨r,hr⟩ := exists_right hg
  obtain ⟨a,ha,ha',hp⟩ := h l hl
  intro f hf
  exact ⟨a,ha,ha',hp.trans ((outgoing hl hr).trans (hr.middle.trans (incoming hs hr hf)))⟩

end Mesh
end ProofAtlas.FPP.Lattice.Oriented
