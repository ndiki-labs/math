module
public meta import Lean.PrivateName
import all C13Order44TwoNumbers

/-! Christian Hissibini, private. Equality in the two-pentagon edge budget
forces a physical return between opposite attached terminal vertices. -/
namespace Erdos556External.C13Order44TerminalFinish

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13TerminalChain C13TerminalSafe
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList member oriented defects)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "termContacts%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

macro "termRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem recruited {n m k : Nat} {G : Graph n} (r : Rim G k) (label : Fin m ↪ Fin n)
    (W : Finset (Fin m)) (hit : 0<∑ i∈W,(touches r (label i)).card) :
    ∃ i∈W,0<(touches r (label i)).card := by
  by_contra! none
  have empty := Finset.sum_eq_zero (s:=W) (fun i hi=>Nat.eq_zero_of_le_zero (none i hi))
  omega

theorem closes (G : Graph 44) (label : Fin 34 ↪ Fin 44)
    (chain : Chain G 34 label [5,5])
    (shorter : MissingShorterOdd G 5) (dense : 377≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13)
    (part : Fin 34→Bool) (c : Bool)
    (proper : ∀ i j,(relation (G.induced label label.injective)).Adj i j→part i≠part j)
    (aSize : (side part c).card=17) (bSize : (side part (!c)).card=17)
    (uPaths : Routes (relation (G.induced label label.injective)) (side part c) [5])
    (vPaths : Routes (relation (G.induced label label.injective)) (side part (!c)) [5]) :
    False := by
  classical
  let Q := G.induced label label.injective
  let H := relation Q
  let U := side part c
  let V := side part (!c)
  have two : Chain G 34 label (List.replicate 2 5) := chain
  obtain ⟨family,apart,clear,cover⟩ := C13PentagonPartitionBudget.realize two
  let charge (i : Fin 2) := directed G (image (family i).vertices) (image label)
  have bound := C13PentagonPartitionBudget.account G family label shorter avoid apart clear cover
  change 2*G.edgeCount≤2*Q.edgeCount+40+2*(∑ i : Fin 2,charge i) at bound
  have disjoint : Disjoint U V := Finset.disjoint_left.mpr (by
    intro x hx hy
    have equality := ((member part c x).mp hx).symm.trans ((member part (!c) x).mp hy)
    cases c <;> cases equality)
  have complete : U∪V=Finset.univ := by
    ext x
    cases z : part x <;> cases c <;> simp [U,V,member,z]
  have left (i : Fin 2) : (∑ w∈U,(touches (family i) (label w)).card)≤17 := by
    have one := C13PentagonTerminalView.contacts G (family i) label shorter avoid (clear i) U uPaths
    change U.card=17 at aSize
    simpa [aSize] using one
  have right (i : Fin 2) : (∑ w∈V,(touches (family i) (label w)).card)≤17 := by
    have one := C13PentagonTerminalView.contacts G (family i) label shorter avoid (clear i) V vPaths
    change V.card=17 at bSize
    simpa [bSize] using one
  have split (i : Fin 2) : charge i=(∑ w∈U,(touches (family i) (label w)).card)+
      ∑ w∈V,(touches (family i) (label w)).card := by
    unfold charge
    rw [(termContacts% Erdos556External.C13PentagonTerminalContacts.count_on),
      ←complete,Finset.sum_union disjoint]
  have top (i : Fin 2) : charge i≤34 := by rw [split]; have u:=left i; have v:=right i;omega
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _=>top i)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at count
  have orientation := oriented H part proper c
  have a := oriented H part proper (!c)
  rw [Bool.not_not] at a
  rw [edge_count] at orientation a
  have Hfull : Q.edgeCount=289 := by rw [aSize,bSize] at orientation;omega
  have firstFull : charge (0 : Fin 2)=34 := by
    have total := Finset.sum_erase_add (Finset.univ : Finset (Fin 2)) charge (Finset.mem_univ 0)
    have rest := Finset.sum_le_sum (s:=Finset.univ.erase (0 : Fin 2)) (fun i _=>top i)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 2)),
      Finset.card_univ,Fintype.card_fin] at rest
    have budget := top (0 : Fin 2)
    omega
  rw [split] at firstFull
  have onLeft := left (0 : Fin 2)
  have onRight := right (0 : Fin 2)
  obtain ⟨x,hx,hitX⟩ := recruited (family 0) label U (by omega)
  obtain ⟨y,hy,hitY⟩ := recruited (family 0) label V (by omega)
  have fullRows (d : Bool) (zero : (∑ z∈side part d,(defects H part d z).card)=0)
      (z : Fin 34) (inZ : z∈side part d) :
      H.degreeIn (sideList part (!d)) z=(side part (!d)).card := by
    have one := Finset.single_le_sum (f:=fun i=>(defects H part d i).card) (fun i _=>Nat.zero_le _) inZ
    have total := (termRow% Erdos556External.C13BipartiteDefects.row_total) H part d z
    omega
  have xDegree := fullRows c (by rw [Hfull,aSize,bSize] at orientation;omega) x hx
  have yDegree := fullRows (!c) (by rw [Hfull,aSize,bSize] at a;omega) y hy
  rw [bSize] at xDegree
  rw [Bool.not_not,aSize] at yDegree
  have density : (side part c).card*(side part (!c)).card≤H.edgeCount+19 := by
    rw [aSize,bSize,edge_count,Hfull]
    decide
  have returns := C13PentagonOpposite19.paths H part c proper (by omega) (by omega) density
    x y hx hy (by omega) (by omega)
  exact avoid (C13PentagonTerminalView.closes G (family 0) label shorter (clear 0) hitX hitY returns)

set_option pp.fullNames true in
#check @closes
#print axioms closes

end Erdos556External.C13Order44TerminalFinish
