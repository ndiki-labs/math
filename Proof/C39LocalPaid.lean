module
import all C46ClosureNumbers
import all C46TruncatedShore
import all C39CycleClosure
import all EvenSeparatorDeficit

namespace Erdos556External.C39LocalPaid
open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped Classical BigOperators
set_option autoImplicit false

private theorem transport {n : Nat} (A : List (Fin n)) (unique : A.Nodup) :
    A.toFinset.toList.Perm A := by
  apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList unique).mpr
  intro x
  simp

theorem bound {n d budget capB : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup) (separation : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (checked : C46ClosureNumbers.Numeric 39 A.length (39-A.length) S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (absent : ¬ExteriorBlockReduction.ContainsExact G 39) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  obtain ⟨distinctA,distinctS,apart⟩ := List.nodup_append.mp (List.nodup_append.mp unique).1
  let U := A.toFinset
  let V := S.toFinset
  let r := 39-A.length
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup distinctA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup distinctS
  have separate : Disjoint U V := by
    apply disjoint_left.mpr
    intro x xA xS
    exact apart x (List.mem_toFinset.mp xA) x (List.mem_toFinset.mp xS) rfl
  have sameUnion : (U∪V).toList.Perm (A++S) := by
    apply (List.perm_ext_iff_of_nodup (U∪V).nodup_toList (List.nodup_append.mp unique).1).mpr
    intro x
    simp [U,V]
  have minimum (x : Fin n) (inside : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA := List.mem_toFinset.mp inside
    have known := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (separation x inA),Nat.add_zero] at known
    have same : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x := sameUnion.countP_eq _
    rwa [same]
  apply EvenSeparatorDeficit.bound G A S B unique separation right
  by_contra! few
  change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ x∈V,(missed G U x).card)≤budget at few
  have cross : (∑ x∈V,(missed G U x).card)≤budget := by omega
  obtain ⟨size,space,interior,outer,rank⟩ := checked
  change A.length+r=39 at size
  change r≤S.length at space
  have room : r≤V.card := by rwa [sizeV]
  obtain ⟨T,choose⟩ := C46TruncatedShore.prepare (r:=r) (target:=39) G U V separate room minimum cross
    (by simpa only [sizeV] using interior) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using rank i)
  have order : Fintype.card T.Vertices=39 := by rw [T.order,sizeU,size]
  obtain ⟨rim,once,edges⟩ := C39CycleClosure.complete (T.graph G) order choose
  apply absent
  refine ⟨Subtype.val ∘ rim,?_ ,?_⟩
  · intro i j same
    exact once (Subtype.ext same)
  intro i
  have successor : Erdos556.next i=i+1 := by
    apply Fin.ext
    change (i.val+1)%39=(i.val+1)%39
    rfl
  rw [successor]
  exact edges i

#print axioms bound
end Erdos556External.C39LocalPaid
