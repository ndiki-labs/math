module
import all C7CoreExclusion
namespace Erdos556External.C7CoreExpand
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
open scoped Classical

variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y z : Fin n}

noncomputable def plus (G : Graph n) (A B : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ Finset.univ.filter (fun z=>Away A B z ∧ 2≤(contacts G B z).card)

theorem plus_mem : z∈plus G A B ↔ z∈A ∨ Away A B z ∧ 2≤(contacts G B z).card := by
  simp [plus]
theorem base : A ⊆ plus G A B := fun _ h=>plus_mem.mpr (Or.inl h)
theorem mirror (h : Away A B z) : Away B A z := ⟨h.2,h.1⟩
theorem outside (h : Away (plus G A B) (plus G B A) z) : Away A B z :=
  ⟨fun e=>h.1 (base e),fun e=>h.2 (base e)⟩

theorem contact (many : 2≤(contacts G A x).card) (u : Fin n) :
    ∃ a,a∈A ∧ G.Adj a x ∧ a≠u := by
  obtain ⟨a,ha,ne⟩ := fresh (U:=contacts G A x) (D:={u}) (by rw [Finset.card_singleton];omega)
  obtain ⟨ea,xa⟩ := member.mp ha
  exact ⟨a,ea,G.symmetric xa,fun e=>ne (Finset.mem_singleton.mpr e)⟩

variable (absent : ¬ContainsExact G 7)
include absent

theorem separate (cl : Clean G A B) : Disjoint (plus G A B) (plus G B A) := by
  apply Finset.disjoint_left.mpr
  intro z hz he
  rcases plus_mem.mp hz with a|⟨oa,ma⟩ <;> rcases plus_mem.mp he with b|⟨ob,mb⟩
  · exact Finset.disjoint_left.mp cl.apart a b
  · exact ob.2 a
  · exact oa.2 b
  obtain ⟨x,hx,xz,_⟩ := contact mb z
  obtain ⟨y,hy,yz,_⟩ := contact ma z
  exact mixed absent cl oa hx hy xz yz

theorem independent (cl : Clean G A B) (rev : Clean G B A) :
    ∀ x∈plus G A B,∀ y∈plus G A B,¬G.Adj x y := by
  intro x hx y hy edge
  rcases plus_mem.mp hx with a|⟨ox,mx⟩ <;> rcases plus_mem.mp hy with b|⟨oy,my⟩
  · exact cl.left _ a _ b edge
  · obtain ⟨v,hv,vy,_⟩ := contact my y
    exact mixed absent cl oy a hv edge vy
  · obtain ⟨v,hv,vx,_⟩ := contact mx x
    exact mixed absent cl ox b hv (G.symmetric edge) vx
  obtain ⟨u,hu,ux,_⟩ := contact mx x
  obtain ⟨v,hv,vy,diff⟩ := contact my u
  exact internal absent rev (mirror ox) (mirror oy) hu hv diff.symm ux vy edge

theorem uniqueSide (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21)
    (oz : Away (plus G A B) (plus G B A) z) (hx : x∈plus G A B) (hy : y∈plus G B A)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  have out := outside oz
  rcases plus_mem.mp hx with a|⟨ox,mx⟩ <;> rcases plus_mem.mp hy with b|⟨oy,my⟩
  · exact mixed absent cl out a b xz yz
  · obtain ⟨v,hv,vy,ne⟩ := contact my x
    exact internal absent cl (mirror oy) out hv a ne vy xz yz
  · obtain ⟨v,hv,vx,ne⟩ := contact mx y
    exact internal absent rev (mirror ox) (mirror out) hv b ne vx yz xz
  obtain ⟨u,hu,ux,_⟩ := contact mx x
  obtain ⟨v,hv,vy,_⟩ := contact my y
  have neq : y≠x := fun e=>Finset.disjoint_left.mp (separate absent cl) hx (e ▸ hy)
  exact opposite absent cl size (mirror oy) ox out hv hu neq vy ux yz xz

omit absent in
theorem weak (oz : Away (plus G A B) (plus G B A) z) : (contacts G B z).card≤1 := by
  by_contra! too
  exact oz.1 (plus_mem.mpr (Or.inr ⟨outside oz,too⟩))

#print axioms uniqueSide
#print axioms independent
end Erdos556External.C7CoreExpand
