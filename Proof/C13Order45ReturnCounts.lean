module
import all C13Order45CommonAnchors
import all C13SmallCliqueMarkedPathBound

/-! Christian Hissibini, private. Couple edge budgets to the number of
actual endpoints of prescribed marked returns. -/
namespace Erdos556External.C13Order45ReturnCounts

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C12CliqueExteriorPaths (attachments distinct_labels)
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def endpoints {n : Nat} (G : Graph n) (W M : Finset (Fin n)) (q : Nat) :
    Finset (Fin n) := M.filter (fun x=>∃ y∈M,Nonempty (On (relation G) q x y (↑W : Set (Fin n))))

theorem noMarkedReturn {n : Nat} {G : Graph n} (T : Triangular G) (avoid : ¬G.ContainsCycle 13)
    {q : Nat} (early : threshold T.a≤q) (late : q≤10) {x y : Fin n}
    (hx : x∈marked T) (hy : y∈marked T) :
    ¬Nonempty (On (relation G) q x y (↑(exterior T) : Set (Fin n))) := by
  rintro ⟨P⟩
  have left : 2≤(attachments G T.vertices x).card := (Finset.mem_filter.mp hx).2
  have right : 0<(attachments G T.vertices y).card := by
    have t : 2≤(attachments G T.vertices y).card := (Finset.mem_filter.mp hy).2
    omega
  obtain ⟨u,v,different,first,last⟩ := distinct_labels left right
  have sum : 12≤clique T.a+q := by
    have exact : ∀ a : Fin 3,clique a+threshold a=12 := by decide +kernel
    have h := exact T.a
    omega
  apply avoid
  apply C13CliqueRestrictedEar.forbidden_length G T.vertices T.complete sum late
  refine ⟨x,y,u,v,different,first,last,P.path,?_⟩
  intro i
  exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (P.contained i)

theorem markedBound {n : Nat} (G : Graph n) (W M : Finset (Fin n)) (inside : M⊆W)
    (q : Nat) (positive : 1≤q) :
    let h := M.card
    let e := (endpoints G W M q).card
    G.edgeCountIn M.toList≤(q-1)*(h-e)/2+e*(h-e)+(RamseyC9.edgePairs e).length := by
  classical
  intro h e
  let E := endpoints G W M q
  let N := M\E
  have sub : E⊆M := Finset.filter_subset _ _
  have dis : Disjoint E N := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have full : E∪N=M := Finset.union_sdiff_of_subset sub
  have length : N.card=h-e := Finset.card_sdiff_of_subset sub
  have free : C13SmallCliqueMarkedPathBound.Free G N q := by
    rintro u v ⟨P⟩
    have hu := Finset.mem_sdiff.mp (head_mem P : u∈N)
    have hv := Finset.mem_sdiff.mp (tail_mem P : v∈N)
    exact hu.2 (Finset.mem_filter.mpr ⟨hu.1,v,hv.1,⟨⟨P.path,fun i=>inside (Finset.sdiff_subset (P.contained i))⟩⟩⟩)
  have edges := (liveEdgeSplit%) G E N dis
  rw [full] at edges
  have within := C13SmallCliqueMarkedPathBound.paid G N positive free
  have eq : (q-1)*(h-e)=(q-1)*N.card := congrArg ((q-1)*·) length.symm
  have cash : G.edgeCountIn N.toList≤(q-1)*(h-e)/2 := by rw [eq];omega
  have cross (x : Fin n) (_ : x∈E) : (row G N x).card≤N.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have sum := Finset.sum_le_sum cross
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,length] at sum
  have power := C13CliqueNineShortBudget.edges_cap G E
  change G.edgeCountIn E.toList≤(RamseyC9.edgePairs e).length at power
  change directed G E N≤e*(h-e) at sum
  omega

theorem oneMarked {n : Nat} (G : Graph n) (W M : Finset (Fin n)) (inside : M⊆W) :
    G.edgeCountIn M.toList≤(RamseyC9.edgePairs (endpoints G W M 1).card).length := by
  classical
  let E := endpoints G W M 1
  let D := M\E
  have sub : E⊆M := Finset.filter_subset _ _
  have apart : Disjoint E D := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : E∪D=M := Finset.union_sdiff_of_subset sub
  have noEdge (x : Fin n) (hx : x∈D) (y : Fin n) (hy : y∈M) :
      ¬(relation G).Adj x y := by
    intro step
    let P := (earOld% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      (inside (Finset.mem_sdiff.mp hx).1) (inside hy) step
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,y,hy,⟨P⟩⟩)
  have cross (X : Finset (Fin n)) (subX : X⊆M) : directed G D X=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    exact fun y hy=>ite_eq_right (noEdge x hx y (subX hy))
  have ledger := (liveEdgeSplit%) G E D apart
  rw [cover,symmetric G E D,cross E sub,Nat.add_zero] at ledger
  have zero := cross D Finset.sdiff_subset
  rw [C13PartitionEdgeLedger.diagonal] at zero
  have ceil := C13CliqueNineShortBudget.edges_cap G E
  change G.edgeCountIn E.toList≤(RamseyC9.edgePairs (endpoints G W M 1).card).length at ceil
  omega

noncomputable def lightEnds {n : Nat} (G : Graph n) (M L : Finset (Fin n)) : Finset (Fin n) :=
  L.filter (fun z=>0<(row G M z).card)

theorem oneLight {n : Nat} (G : Graph n) (M L : Finset (Fin n)) :
    directed G M L≤M.card*(lightEnds G M L).card := by
  classical
  rw [symmetric G M L,directed_rows]
  let A := lightEnds G M L
  have each (z : Fin n) (hz : z∈L) : (row G M z).card ≤ (if z∈A then M.card else 0) := by
    by_cases atA : z∈A
    · rw [ite_eq_left atA]
      exact Finset.card_le_card (Finset.filter_subset (fun x=>G.adj z x=true) M)
    have zero : (row G M z).card=0 := by
      by_contra! positive
      exact atA (Finset.mem_filter.mpr ⟨hz,Nat.pos_of_ne_zero positive⟩)
    simp [atA,zero]
  have eq : L.filter (·∈A)=A := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hz⟩⟩
  have paid := Finset.sum_le_sum each
  rwa [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at paid

#print axioms markedBound
#print axioms oneMarked
#print axioms oneLight
end Erdos556External.C13Order45ReturnCounts
