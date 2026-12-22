module
import all C7TriangleDiamond
namespace Erdos556External.C7TriangleFree
open C7ThetaTrace C7ThetaRules C7TriangleGap C7TriangleRows C7TriangleDiamond
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n} {T : Tri G} {i j : Fin 3} {x y : Fin n}

def tri {x y z : Fin n} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : Tri G := by
  have inj : Function.Injective ![x,y,z] := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne xy h).elim
    · exact (ne xz h).elim
    · exact (ne xy h.symm).elim
    · rfl
    · exact (ne yz h).elim
    · exact (ne xz h.symm).elim
    · exact (ne yz h.symm).elim
    rfl
  refine ⟨⟨![x,y,z],inj⟩,?_⟩
  intro i j d
  fin_cases i <;> fin_cases j
  · exact (d rfl).elim
  · exact xy
  · exact xz
  · exact G.symmetric xy
  · exact (d rfl).elim
  · exact yz
  · exact G.symmetric xz
  · exact G.symmetric yz
  exact (d rfl).elim

variable (bd : Floor G δ)
include bd

theorem common (xy : G.Adj x y) {z w : Fin n} (xz : G.Adj x z) (yz : G.Adj y z)
    (xw : G.Adj x w) (yw : G.Adj y w) : z=w := by
  by_contra zw
  have far : Out (tri xy xz yz) w := by
    intro i
    fin_cases i
    · exact ne xw
    · exact ne yw
    exact zw
  exact diamond bd (i:=0) (j:=1) (by decide) ⟨far,xw⟩ ⟨far,yw⟩

noncomputable def part (T : Tri G) (i : Fin 3) (x : Fin n) :=
  off T (T.t i) ∪ off T x

theorem large (hx : Touch T i x) : 2*δ-4≤(part T i x).card := by
  have le : row G x ∩ rim T ⊆ {T.t i} := by
    intro z hz
    obtain ⟨link,core⟩ := Finset.mem_inter.mp hz
    obtain ⟨j,rfl⟩ := mem_rim.mp core
    by_cases same : i=j
    · rw [same]
      exact Finset.mem_singleton_self _
    exact (diamond bd same hx ⟨hx.1,G.symmetric (mem_row.mp link)⟩).elim
  have up := Finset.card_le_card le
  rw [Finset.card_singleton] at up
  have overlap : (off T (T.t i) ∩ off T x).card≤1 := by
    apply Finset.card_le_one.mpr
    intro z hz w hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    obtain ⟨c,d⟩ := Finset.mem_inter.mp hw
    exact common bd hx.2 (mem_off.mp a).2 (mem_off.mp b).2 (mem_off.mp c).2 (mem_off.mp d).2
  have := bd.minimum x
  have := C7TriangleRows.split T x
  have := touch_lower bd T i
  have := Finset.card_union_add_card_inter (off T (T.t i)) (off T x)
  unfold part
  omega

theorem separate (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) :
    Disjoint (part T i x) (part T j y) := by
  apply Finset.disjoint_left.mpr
  intro z left right
  rcases Finset.mem_union.mp left with a|a <;> rcases Finset.mem_union.mp right with b|b
  · exact diamond bd ij (off_touch.mp a) (off_touch.mp b)
  · exact gap1 bd ij (off_touch.mp a) hy (G.symmetric (mem_off.mp b).2)
  · exact gap1 bd ij hx (off_touch.mp b) (mem_off.mp a).2
  have xy : x≠y := by
    rintro rfl
    exact diamond bd ij hx hy
  exact gap2 bd ij hx hy xy (mem_off.mp a).1 (mem_off.mp a).2 (mem_off.mp b).2

theorem noTri (T : Tri G) : False := by
  choose x h using fun i=>deeper bd T (T.t i)
  have hit (i : Fin 3) : Touch T i (x i) := h i
  have bound : 3+Fintype.card (Fin 3)*(2*δ-4)≤n := by
    apply pack T (fun i=>part T i (x i))
    · intro i y hy
      rcases Finset.mem_union.mp hy with a|a <;> exact (mem_off.mp a).1
    · intro i j d
      exact separate bd d (hit i) (hit j)
    exact fun i=>large bd (hit i)
  rw [Fintype.card_fin] at bound
  have := bd.stock
  have := bd.small
  omega

theorem triangle_free : ¬ContainsExact G 3 := by
  rintro ⟨f,one,cycle⟩
  apply noTri bd
  refine ⟨⟨f,one⟩,?_⟩
  intro i j ne
  have alternate : ∀ i j : Fin 3,i≠j→Erdos556.next i=j ∨ Erdos556.next j=i := by decide +kernel
  change G.Adj (f i) (f j)
  rcases alternate i j ne with turn|turn
  · exact turn ▸ cycle i
  exact G.symmetric (turn ▸ cycle j)

#print axioms triangle_free
end Erdos556External.C7TriangleFree
