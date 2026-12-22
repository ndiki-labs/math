module
import all C13TerminalChain

/-! Christian Hissibini, private. Every deletion in the checked cut
chain retains an actual rim in the original graph. The transported
rims are pairwise vertex-disjoint and avoid the terminal cut. -/
namespace Erdos556External.C13PhysicalRims

open RamseyC12 C12RostaFrame C13RimExterior C13TerminalChain
set_option autoImplicit false

structure Layer {n : Nat} (G : Graph n) where
  order : Nat
  rim : Rim G order
  large : 5≤order
  odd : order%2=1

def Layer.transport {n m : Nat} {G : Graph n} (embed : Fin m ↪ Fin n)
    (A : Layer (G.induced embed embed.injective)) : Layer G where
  order := A.order
  rim := ⟨A.rim.vertices.trans embed,fun i j step=>A.rim.follows i j step⟩
  large := A.large
  odd := A.odd

def separated {n : Nat} {G : Graph n} (A B : Layer G) : Prop :=
  Disjoint (Set.range A.rim.vertices) (Set.range B.rim.vertices)

theorem transport_separated {n m : Nat} {G : Graph n} (embed : Fin m ↪ Fin n)
    {A B : Layer (G.induced embed embed.injective)} (apart : separated A B) :
    separated (A.transport embed) (B.transport embed) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have same : A.rim.vertices a=B.rim.vertices b := embed.injective (ha.trans hb.symm)
  exact Set.disjoint_left.mp apart ⟨a,rfl⟩ ⟨b,same.symm⟩

theorem layers {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) :
    ∃ rows : List (Layer G),
      rows.map Layer.order=lengths ∧ rows.Pairwise separated ∧
      (∀ A∈rows,Disjoint (Set.range A.rim.vertices) (Set.range label)) := by
  induction chain with
  | stop => exact ⟨[],rfl,by simp,by simp⟩
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    obtain ⟨rows,orders,apart,last⟩ := ih
    let first : Layer G := ⟨k,r,large,odd⟩
    let lift : Layer E.graph→Layer G := Layer.transport E.label
    refine ⟨first::rows.map lift,?_,?_,?_⟩
    · have keep : Layer.order ∘ lift=Layer.order := rfl
      rw [List.map_cons,List.map_map,keep,orders]
    · apply List.pairwise_cons.mpr
      refine ⟨?_,?_⟩
      · intro B hb
        obtain ⟨A,_,rfl⟩ := List.mem_map.mp hb
        apply Set.disjoint_left.mpr
        intro x hx hy
        obtain ⟨i,hi⟩ := hx
        obtain ⟨j,hj⟩ := hy
        exact E.fresh (A.rim.vertices j) i (hi.trans hj.symm)
      apply List.pairwise_map.mpr
      exact apart.imp (fun p=>transport_separated E.label p)
    intro B hb
    rcases List.mem_cons.mp hb with rfl | later
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      exact E.fresh (label j) i (hi.trans hj.symm)
    obtain ⟨A,belongs,rfl⟩ := List.mem_map.mp later
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    have same := E.label.injective (hi.trans hj.symm)
    exact Set.disjoint_left.mp (last A belongs) ⟨i,rfl⟩ ⟨j,same.symm⟩

set_option pp.fullNames true in
#check @layers
#print axioms layers

end Erdos556External.C13PhysicalRims
