module
import all C13SmallCliqueChordCap

/-! Christian Hissibini, private. Pair the positions separated by the
shorter-return threshold and count the clique incidences jointly. -/
namespace Erdos556External.C13SmallCliquePathContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13ColourSmallCliqueReturns (Triangular)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row by_image directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n}

def pairs (a : Fin 3) (p : Nat) : Nat := min (threshold a) (p+1-threshold a)

theorem sameAnchor (T : Triangular G) {i j : Fin (T.route.length+1)}
    (lower : threshold T.a ≤ j.val-i.val) (upper : j.val-i.val < T.route.length)
    {x y : Fin (clique T.a)} (hx : x∈attachments G T.vertices (T.route.route.path.vertex i))
    (hy : y∈attachments G T.vertices (T.route.route.path.vertex j)) : x=y := by
  by_contra ne
  let M := T.route
  let P := M.route.path
  have tPos : 1≤threshold T.a := by unfold threshold base;have := T.a.isLt;omega
  have ordered : i.val≤j.val := by omega
  let W := segment P i j ordered
  have clean (u : Fin (j.val-i.val+1)) : W.path.vertex u∉Set.range T.vertices := by
    obtain ⟨v,_,_,hit⟩ := W.contained u
    exact hit ▸ M.route.exterior v
  have impossible := M.minimal (j.val-i.val) lower
    ⟨P.vertex i,P.vertex j,x,y,ne,attached hx,attached hy,W.path,clean⟩
  have long := T.long
  have top : threshold T.a ≤ 9 := by unfold threshold base;have := T.a.isLt;omega
  have same : M.length=T.route.length := rfl
  omega

private theorem coupled (T : Triangular G) {i j : Fin (T.route.length+1)}
    (space : j.val=i.val+threshold T.a) :
    (attachments G T.vertices (T.route.route.path.vertex i)).card+
    (attachments G T.vertices (T.route.route.path.vertex j)).card ≤ clique T.a-1 := by
  classical
  let M := T.route
  let P := M.route.path
  let A := attachments G T.vertices (P.vertex i)
  let B := attachments G T.vertices (P.vertex j)
  have individual (u : Fin (M.length+1)) : (attachments G T.vertices (P.vertex u)).card ≤ clique T.a-1 :=
    (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (M.route.exterior u)
  change A.card+B.card ≤ _
  by_cases emptyA : A=∅
  · simpa only [emptyA,Finset.card_empty,Nat.zero_add] using individual j
  by_cases emptyB : B=∅
  · simpa only [emptyB,Finset.card_empty,Nat.add_zero] using individual i
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr emptyA
  obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr emptyB
  have eq {x y : Fin (clique T.a)} (hx : x∈A) (hy : y∈B) : x=y := by
    have top : threshold T.a≤9 := by unfold threshold base;have := T.a.isLt;omega
    have long := T.long
    exact sameAnchor T (i:=i) (j:=j) (by omega) (by omega) hx hy
  have aOne : A.card ≤ 1 := Finset.card_le_one.mpr fun _ hu _ hv=>(eq hu hy).trans (eq hv hy).symm
  have bOne : B.card ≤ 1 := Finset.card_le_one.mpr fun _ hu _ hv=>(eq hx hu).symm.trans (eq hx hv)
  have pos : 3 ≤ clique T.a := by unfold clique;omega
  omega

theorem paid (T : Triangular G) :
    directed G (C13SmallCliqueChordCap.pathSet T) (cliqueSet T.vertices) ≤
      (clique T.a-1)*(T.route.length+1-pairs T.a T.route.length) := by
  classical
  let p := T.route.length
  let t := threshold T.a
  let cap := clique T.a-1
  let k := pairs T.a p
  let V : Fin (p+1) ↪ Fin n := ⟨T.route.route.path.vertex,T.route.route.path.injective⟩
  let a (i : Nat) : Fin (p+1) := ⟨i%(p+1),Nat.mod_lt _ (by omega)⟩
  let w (i : Nat) := (attachments G T.vertices (V (a i))).card
  have hT : t<p+1 := by
    have top : threshold T.a ≤ 9 := by unfold threshold base;have := T.a.isLt;omega
    have := T.long
    omega
  have kL : k ≤ t := min_le_left _ _
  have kR : k ≤ p+1-t := min_le_right _ _
  have single (i : Nat) : w i ≤ cap :=
    (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (T.route.route.exterior (a i))
  have pair (i : Nat) (hi : i∈Finset.range k) : w i+w (t+i) ≤ cap := by
    have hi := Finset.mem_range.mp hi
    have eq₁ : (a i).val=i := Nat.mod_eq_of_lt (by omega)
    have eq₂ : (a (t+i)).val=t+i := Nat.mod_eq_of_lt (by omega)
    exact coupled T (i:=a i) (j:=a (t+i)) (by rw [eq₁,eq₂];omega)
  have real : directed G (C13SmallCliqueChordCap.pathSet T) (cliqueSet T.vertices)=
      ∑ i∈Finset.range (p+1),w i := by
    change directed G (Finset.univ.map V) (Finset.univ.map T.vertices)=_
    rw [directed_rows,Finset.sum_map,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have eq : a i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    dsimp [w]
    rw [eq,by_image]
    rfl
  have split (m l : Nat) (g : Nat→Nat) :
      (∑ x∈Finset.range (m+l),g x)=(∑ x∈Finset.range m,g x)+(∑ x∈Finset.range l,g (m+x)) :=
    Finset.sum_range_add _ _ _
  have lEq : t=k+(t-k) := by omega
  have rEq : p+1=t+(k+(p+1-t-k)) := by omega
  have newLeft := split k (t-k) w
  have newRight := split k (p+1-t-k) (fun i=>w (t+i))
  have subtotal := split t (k+(p+1-t-k)) w
  rw [←lEq] at newLeft
  rw [←rEq] at subtotal
  rw [real,subtotal,newLeft,newRight]
  have work := Finset.sum_le_sum (s:=Finset.range k) pair
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at work
  have left := Finset.sum_le_sum (s:=Finset.range (t-k)) (fun i _=>single (k+i))
  have right := Finset.sum_le_sum (s:=Finset.range (p+1-t-k)) (fun i _=>single (t+(k+i)))
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at left right
  have budget : k*cap+(t-k)*cap+(p+1-t-k)*cap=(clique T.a-1)*(T.route.length+1-pairs T.a T.route.length) := by
    rw [←Nat.add_mul,←Nat.add_mul]
    have index : k+(t-k)+(p+1-t-k)=p+1-k := by omega
    rw [index,Nat.mul_comm]
  omega

#print axioms paid
end Erdos556External.C13SmallCliquePathContacts
