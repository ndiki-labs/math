module
public meta import Lean.PrivateName
import all C13Order47NearCompleteRoutes
import all C13Order46LastCuts

/-! Christian Hissibini, private. All six order-47 terminal profiles
with two pentagons, at most one missing bipartite edge and at most one
edge between the pentagons are excluded on the original block. -/
namespace Erdos556External.C13Order47Boundary

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "terminalSum%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

theorem excludes {m : Nat} (G : Graph 47) (F : Fin m ↪ Fin 47)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (dense : 389≤G.edgeCount) (two : (relation G).IsTwoConnected)
    (family : Fin 2 → Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    (clean : ∀ i, Disjoint (Set.range (family i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block family F)=Finset.univ)
    (narrow : C13RimCutContacts.count (family 0) (family 1)≤1)
    (part : Fin m → Bool)
    (sizes : ∀ c,(side part c).card + (side part (!c)).card = 37)
    (small : ∀ c,(side part c).card ≤ 20)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y → part x ≠ part y)
    (near : ∀ c,(side part c).card*(side part (!c)).card-(relation (G.induced F F.injective)).edgeCount≤1) :
    False := by
  classical
  let H := relation (G.induced F F.injective)
  have ample (c : Bool) : 8≤(side part c).card := by
    have h := sizes c
    have h' := small (!c)
    omega
  have costs (c : Bool) (x : Fin m) (hx : x∈side part c) : (defects H part c x).card≤1 := by
    have led := oriented H part proper c
    have one := Finset.single_le_sum (s:=side part c) (fun (z : Fin m) _ => Nat.zero_le (defects H part c z).card) hx
    have budget := near c
    change (side part c).card*(side part (!c)).card-H.edgeCount≤1 at budget
    omega
  let U := side part true
  let V := side part false
  have uPath : C13ShortMarkedPaths.Routes H U :=
    C13Order46ShoreRoutes.bounded_losses H part true (W:=U) (Finset.Subset.refl _)
      (by exact (by decide : 5≤8).trans (ample true)) 1 (by exact (by decide : 6≤8).trans (ample false)) (costs true)
  have vPath : C13ShortMarkedPaths.Routes H V :=
    C13Order46ShoreRoutes.bounded_losses H part false (W:=V) (Finset.Subset.refl _)
      (by exact (by decide : 5≤8).trans (ample false)) 1 (by exact (by decide : 6≤8).trans (ample true)) (costs false)
  have opposite : C13OddRimOppositeContacts.Opposite H U V := by
    intro x hx y hy
    exact C13OppositeThresholdRoutes.paths H part true U (Finset.Subset.refl _) 1 1
      ((by decide : 6≤8).trans (ample true)) ((by decide : 3≤8).trans (ample true))
      (ample false) (costs true) hx hy (costs false y hy)
  let contacts (i : Fin 2) := directed G (image (family i).vertices) (image F)
  have totalContacts (i : Fin 2) : contacts i ≤ 21 := by
    have pay := C13OppositeTerminalBudget.pentagon G (family i) F short avoid (clean i)
      U V (C13Order46ShoreRoutes.opposite_disjoint part true (Finset.Subset.refl U) (Finset.Subset.refl V))
      uPath vPath opposite
    have total : U.card+V.card=m := size_sum part true
    have u := small true
    have v := small false
    change U.card≤20 at u
    change V.card≤20 at v
    change contacts i≤C13OppositeTerminalBudget.rate m U.card V.card at pay
    unfold C13OppositeTerminalBudget.rate at pay
    have h := max_le_iff.mpr ⟨u,v⟩
    omega
  have edgeCap : H.edgeCount≤342 := by
    have fac : ∀ a b : Fin 21,a.val+b.val=37 → a.val*b.val≤342 := by decide +kernel
    have cap := fac ⟨U.card,Nat.lt_succ_of_le (small true)⟩ ⟨V.card,Nat.lt_succ_of_le (small false)⟩ (sizes true)
    change (side part true).card*(side part (!true)).card≤342 at cap
    have led := oriented H part proper true
    omega
  have ledger := C13PentagonPartitionBudget.account G family F short avoid apart clean cover
  rw [← edge_count (G.induced F F.injective)] at ledger
  change 2*G.edgeCount ≤ 2*H.edgeCount+20+20+2*(∑ i,contacts i) at ledger
  have indices : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide +kernel
  rw [indices,Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton] at ledger
  have greater (i : Fin 2) : 2<contacts i := by
    have x := totalContacts 0
    have y := totalContacts 1
    have cases : i=0 ∨ i=1 := by
      have small := i.isLt
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases cases with rfl|rfl <;> omega
  have twoAnchors (i : Fin 2) :
      ∃ x y : Fin m, x≠y ∧ ∃ a b : Fin 5,
        (relation G).Adj ((family i).vertices a) (F x) ∧
        (relation G).Adj ((family i).vertices b) (F y) := by
    let W := Finset.univ.filter (fun x => 0<(touches (family i) (F x)).card)
    have many : 1<W.card := by
      have row (x : Fin m) : (touches (family i) (F x)).card ≤ if x∈W then 2 else 0 := by
        have cap := at_most_two_contacts G (family i) (by decide) (by decide) short (F x)
          (fun j eq => Set.disjoint_left.mp (clean i) ⟨j,eq⟩ ⟨x,rfl⟩)
        by_cases h : x∈W
        · simpa only [ite_eq_left h] using cap
        have no : ¬0<(touches (family i) (F x)).card := fun pos =>
          h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)
        simp only [ite_eq_right h]
        omega
      have total := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => row x)
      rw [←Finset.sum_filter] at total
      have keep : (Finset.univ : Finset (Fin m)).filter (fun x => x∈W)=W := by ext x; simp
      rw [keep,Finset.sum_const,Nat.nsmul_eq_mul] at total
      have big := greater i
      change 2 < directed G (image (family i).vertices) (image F) at big
      rw [(terminalSum% Erdos556External.C13PentagonTerminalContacts.count_on)] at big
      omega
    obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp many
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hy).2
    exact ⟨x,y,diff,a,b,(touches_iff _ _ _).mp ha,(touches_iff _ _ _).mp hb⟩
  have complete (v : Fin 47) : v∈Set.range (family 0).vertices ∨
      v∈Set.range (family 1).vertices ∨ v∈Set.range F := by
    have present : v ∈ (Finset.univ : Finset (Option (Fin 2))).biUnion
        (C13PentagonPartitionBudget.block family F) := by rw [cover];exact Finset.mem_univ _
    obtain ⟨piece,_,whereV⟩ := Finset.mem_biUnion.mp present
    cases piece with
    | none => exact Or.inr (Or.inr (by simpa [C13PentagonPartitionBudget.block,image] using whereV))
    | some k =>
      have cases : k=0 ∨ k=1 := by
        have small := k.isLt
        rcases (show k.val=0 ∨ k.val=1 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases cases with rfl|rfl
      · exact Or.inl (by simpa [C13PentagonPartitionBudget.block,image] using whereV)
      · exact Or.inr (Or.inl (by simpa [C13PentagonPartitionBudget.block,image] using whereV))
  obtain ⟨x₀,x₁,xd,a₀,a₁,ax,bx⟩ := twoAnchors 0
  obtain ⟨y₀,y₁,yd,b₀,b₁,ay,by'⟩ := twoAnchors 1
  have routes {x y : Fin m} (ne : x≠y) := C13Order47NearCompleteRoutes.all_routes H part proper ample near ne
  exact avoid (C13TwoPentagonTerminalClosure.excludes G (family 0) (family 1) F two complete
    (apart (by decide)) (clean 0) (clean 1) narrow
    (fun ne => (routes ne).1) (fun ne => (routes ne).2) xd yd ax bx ay by')

#print axioms excludes
end Erdos556External.C13Order47Boundary
