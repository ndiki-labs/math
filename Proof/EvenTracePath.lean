module
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
A graph path with its exact finite set of visited vertices. -/
namespace Erdos556External.EvenTracePath

open RamseyC9 Finset
open scoped Classical
set_option autoImplicit false

structure Trace {n : Nat} (G : Graph n) (visited : Finset (Fin n)) (a b : Fin n) where
  length : Nat
  path : G.SimplePath length a b
  visits : Finset.univ.image path.vertex = visited

namespace Trace

theorem vertex_mem {n : Nat} {G : Graph n} {visited : Finset (Fin n)} {a b : Fin n}
    (P : Trace G visited a b) (i : Fin (P.length+1)) : P.path.vertex i∈visited :=
  (congrArg (fun s => P.path.vertex i∈s) P.visits).mp (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem card {n : Nat} {G : Graph n} {visited : Finset (Fin n)} {a b : Fin n}
    (P : Trace G visited a b) : visited.card=P.length+1 := by
  have count := congrArg Finset.card P.visits
  rw [card_image_of_injective _ P.path.injective,card_univ,Fintype.card_fin] at count
  exact count.symm

noncomputable def one {n : Nat} {G : Graph n} {a b : Fin n} (edge : G.Adj a b) :
    Trace G {a,b} a b where
  length := 1
  path := Graph.SimplePath.one edge
  visits := by
    ext z
    constructor
    · intro hx
      obtain ⟨i,_,whereAt⟩ := mem_image.mp hx
      change (if i.val=0 then a else b)=z at whereAt
      split at whereAt
      · exact mem_insert.mpr (.inl whereAt.symm)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr whereAt.symm))
    · intro hz
      rcases mem_insert.mp hz with rfl|old
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      obtain rfl := mem_singleton.mp old
      exact mem_image.mpr ⟨1,mem_univ _,rfl⟩

noncomputable def snoc {n : Nat} {G : Graph n} {visited : Finset (Fin n)} {a b c : Fin n}
    (P : Trace G visited a b) (fresh : c∉visited) (edge : G.Adj b c) :
    Trace G (insert c visited) a c := by
  classical
  have noHit (i : Fin (P.length+1)) : P.path.vertex i≠c :=
    fun eq=>fresh (eq ▸ P.vertex_mem i)
  let Q := P.path.snoc c noHit edge
  refine ⟨P.length+1,Q,?_⟩
  ext z
  constructor
  · intro hx
    obtain ⟨i,_,atI⟩ := mem_image.mp hx
    induction i using Fin.lastCases with
    | last =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_last] at atI
      exact mem_insert.mpr (.inl atI.symm)
    | cast i =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc] at atI
      exact mem_insert_of_mem (atI ▸ P.vertex_mem i)
  · intro hz
    rcases mem_insert.mp hz with rfl | old
    · exact mem_image.mpr ⟨Fin.last (P.length+1),mem_univ _,by
        simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_last]⟩
    rw [←P.visits] at old
    obtain ⟨i,_,atI⟩ := mem_image.mp old
    exact mem_image.mpr ⟨i.castSucc,mem_univ _,by
      simpa only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc] using atI⟩

end Trace

#print axioms Trace.snoc

end Erdos556External.EvenTracePath
