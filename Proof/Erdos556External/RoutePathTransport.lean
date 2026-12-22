module
import all Erdos556External.TwoTerminalRoutes
import all Erdos556.OddWindows

/-! Private selected recruitment conclusion. Christian Hissibini.
G.Walk recruitment and representation transport are supports of ONE
scientific graph conclusion, not two progress units. -/
namespace Erdos556External.RoutePathTransport
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

/-- The same vertices and edges, with exact length and no added witness. -/
def toIndexed {V:Type u} {G:SimpleGraph V} {a b:V}
    (w:G.Walk a b) (simple:w.IsPath):Path G.Adj (w.length+1) where
  vertex i:=w.getVert i.val
  injective:=by
    intro i j same
    apply Fin.ext
    exact simple.getVert_injOn (by change i.val ≤ w.length;have:=i.isLt;omega)
      (by change j.val ≤ w.length;have:=j.isLt;omega) same
  step:=by
    intro i
    change G.Adj (w.getVert i.val) (w.getVert (i.val+1))
    exact w.adj_getVert_succ (i:=i.val) (by have:=i.isLt;omega)

/-- The only selected recruitment root: actual indexed simple paths with
terminal cleanliness, endpoint injections and pairwise vertex-disjointness.
The initial cycle/path terminal sets are inputs still to be recruited by D3. -/
theorem recruit_indexed {V:Type u} [Finite V] (G:SimpleGraph V) (k:Nat)
    (connected:∀S:Set V,S.ncard < k → (G.induce Sᶜ).Connected)
    (A B:Finset V) (largeA:k ≤ A.card) (largeB:k ≤ B.card):
    ∃a b:Fin k → V,Function.Injective a ∧ Function.Injective b ∧
      ∃length:Fin k → Nat,∃paths:∀i,Path G.Adj (length i+1),
        (∀i,a i∈A ∧ b i∈B ∧
          (paths i).vertex ⟨0,by omega⟩=a i ∧
          (paths i).vertex ⟨length i,by omega⟩=b i ∧
          (∀s,(paths i).vertex s∈A → (paths i).vertex s=a i) ∧
          (∀s,(paths i).vertex s∈B → (paths i).vertex s=b i)) ∧
        ∀i j,i≠j → ∀s t,(paths i).vertex s≠(paths j).vertex t := by
  obtain ⟨a,b,walks,injectA,injectB,valid,disjoint⟩:=TwoTerminalRoutes.recruit G k connected A B largeA largeB
  let length:Fin k → Nat:=fun i=>(walks i).length
  let paths:∀i:Fin k,Path G.Adj (length i+1):=fun i=>toIndexed (walks i) (valid i).2.2.1
  refine ⟨a,b,injectA,injectB,length,paths,?_,?_⟩
  · intro i
    refine ⟨(valid i).1,(valid i).2.1,?_,?_,?_,?_⟩
    · exact (walks i).getVert_zero
    · exact (walks i).getVert_length
    · intro s member
      exact (valid i).2.2.2.1 _ ((walks i).getVert_mem_support s.val) member
    · intro s member
      exact (valid i).2.2.2.2 _ ((walks i).getVert_mem_support s.val) member
  · intro i j different s t same
    have values:(walks i).getVert s.val=(walks j).getVert t.val:=same
    apply disjoint i j different _ ((walks i).getVert_mem_support s.val)
    rw [values]
    exact (walks j).getVert_mem_support t.val

#check toIndexed
#print axioms toIndexed
#check recruit_indexed
#print axioms recruit_indexed
end Erdos556External.RoutePathTransport
