module
import all Erdos556External.CliqueForestCompletion

/-! Private #556, Christian Hissibini. Necessary recruitment for
r85 C11-STABLES and C13-NOYAU-9-12. A forest records actual paths,
actual eligible exterior witnesses, the whole clique vertex domain and
the component count. Geometry alone does not recruit a maximal forest.
The intended consumer is the global stable-set bound, still OPEN.
-/
namespace Erdos556External.CliqueWitnessForest
open Erdos556 Erdos556Splices
set_option autoImplicit false

structure Forest {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C eligible : List (Fin N)) (j : Nat) where
  witnesses : List (Fin N)
  witnessOrder : witnesses.length=j
  witnessEligible : witnesses⊆eligible
  distinct : (C++witnesses).Nodup
  components : List (List (Fin N))
  nonempty : ∀ p∈components,p≠[]
  chains : ∀ p∈components,Chain (fun x y => colour x y=c) p
  endpoints : ∀ p∈components,∀ x,p.head?=some x ∨ p.getLast?=some x → x∈C
  vertices : components.flatten.Perm (C++witnesses)
  componentOrder : components.length+j=C.length

theorem cycle {N j : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C eligible : List (Fin N))
    (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=c)
    (forest : Forest colour c C eligible j) (three : 3≤C.length+j) :
    MonochromaticCycle (C.length+j) colour := by
  have size : forest.components.flatten.length=C.length+j := by
    have h:=forest.vertices.length_eq
    simpa only [List.length_append,forest.witnessOrder] using h
  have nd : forest.components.flatten.Nodup := forest.vertices.nodup_iff.mpr forest.distinct
  have actual := CliqueForestCompletion.cycle_from_actual_components colour c C clique forest.components
    forest.nonempty forest.chains nd forest.endpoints (by omega)
  simpa only [size] using actual

theorem zero {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C eligible : List (Fin N)) (distinct : C.Nodup) :
    Nonempty (Forest colour c C eligible 0) := by
  let components := C.map (fun x => [x])
  have flattened : components.flatten=C := by
    induction C with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (List.nodup_cons.mp distinct).2
      simpa only [components,List.map_cons,List.flatten_cons,List.singleton_append] using congrArg (List.cons x) tail
  have chunk : ∀ p∈components,∃ x∈C,p=[x] := by
    intro p hp
    obtain ⟨x,hx,equal⟩ := List.mem_map.mp hp
    exact ⟨x,hx,equal.symm⟩
  refine ⟨{
    witnesses := []
    witnessOrder := rfl
    witnessEligible := by simp
    distinct := by simpa using distinct
    components := components
    nonempty := ?_
    chains := ?_
    endpoints := ?_
    vertices := by rw [flattened];simpa using List.Perm.refl C
    componentOrder := by simp [components] }⟩
  · intro p hp
    obtain ⟨x,_,rfl⟩ := chunk p hp
    simp
  · intro p hp
    obtain ⟨x,_,rfl⟩ := chunk p hp
    exact .single x
  · intro p hp y hy
    obtain ⟨x,hx,rfl⟩ := chunk p hp
    have same : x=y := by simpa using hy
    exact same ▸ hx

theorem reverse_chain {V : Type} {edge : V → V → Prop}
    (symmetric : ∀ x y,edge x y → edge y x) (p : List V) (chain : Chain edge p) :
    Chain edge p.reverse := by
  induction chain with
  | nil => exact .nil
  | single x => exact .single x
  | @cons x y tail xy _ ih =>
    simpa only [List.reverse_cons] using
      joinChain ih (.single x) (by simp) rfl (symmetric x y xy)

#print axioms Erdos556External.CliqueWitnessForest.cycle
#print axioms Erdos556External.CliqueWitnessForest.zero
#print axioms Erdos556External.CliqueWitnessForest.reverse_chain
end Erdos556External.CliqueWitnessForest
