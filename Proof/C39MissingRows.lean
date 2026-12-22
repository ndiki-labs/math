module
import all C39Selection
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.CutEdgeBudget
namespace Erdos556External.C39Selection
open Erdos556 RamseyC9 EdgeDeficitBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {c : Col} {b : Fin 3} {A B W Z : Finset V}

private theorem blank (sym : ∀ x y,c x y=c y x) (U : Finset V) (free : indep c b U) :
    ((missing (colourGraph c sym b)).edgeCountIn U.toList) = Nat.choose U.card 2 := by
  have zero := CutEdgeBudget.independent_edges_zero (colourGraph c sym b) U.toList
    (fun x hx y hy e=>free x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) e.1 e.2)
  have eq := edges_partition (colourGraph c sym b) U.toList U.nodup_toList
  rwa [zero,Nat.zero_add,Finset.length_toList] at eq

theorem absent (sym : ∀ x y,c x y=c y x) (xs : List V) (U T : Finset V)
    (inU : U⊆xs.toFinset) (inT : T⊆xs.toFinset) (sep : Disjoint U T)
    (left : indep c b U) (right : indep c b T) :
    Nat.choose U.card 2+Nat.choose T.card 2≤(missing (colourGraph c sym b)).edgeCountIn xs := by
  let G := missing (colourGraph c sym b)
  have nd : (U.toList++T.toList).Nodup := by
    refine List.nodup_append.mpr ⟨U.nodup_toList,T.nodup_toList,?_⟩
    intro x hu y ht eq;subst y
    exact Finset.disjoint_left.mp sep (Finset.mem_toList.mp hu) (Finset.mem_toList.mp ht)
  have sub : U.toList++T.toList⊆xs := by
    intro x hx
    apply List.mem_toFinset.mp
    rcases List.mem_append.mp hx with h|h
    · exact inU (Finset.mem_toList.mp h)
    exact inT (Finset.mem_toList.mp h)
  obtain ⟨ys,perm,part⟩ := List.subperm_of_subset nd sub
  have le := sublist_edges G part
  rw [G.edgeCountIn_perm perm,G.edgeCountIn_append] at le
  have a : G.edgeCountIn U.toList=Nat.choose U.card 2 := blank sym U left
  have d : G.edgeCountIn T.toList=Nat.choose T.card 2 := blank sym T right
  change Nat.choose U.card 2+Nat.choose T.card 2≤G.edgeCountIn xs
  omega

theorem thirtyNine (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (left : 57≤A.card) (right : 57≤B.card) (stock : 38≤Z.card)
    (xs : List V) (inW : W=xs.toFinset) (sym : ∀ x y,c x y=c y x) :
    182≤(missing (colourGraph c sym b)).edgeCountIn xs := by
  obtain ⟨v,hv,hit⟩ : ∃ v∈Z,hits c b B v ∨ hits c b A v := by
    by_contra! none
    exact recruit L left (by omega) (by omega) (fun w h=>(none w h).2) (fun w h=>(none w h).1)
  have pair {P Q : Finset V} (layout : Layout c b P Q W Z) (rev : Layout c b Q P W Z)
      (big : 57≤P.card) (wide : 57≤Q.card) (found : hits c b Q v) :
      182≤(missing (colourGraph c sym b)).edgeCountIn xs := by
    obtain ⟨U,hU,size,first,seen⟩ := force layout big (by omega) v (layout.sub hv) found
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    obtain ⟨T,hT,more,second,look⟩ := force rev wide (by omega) w (layout.sub (hU hw)) (seen _ hw)
    have disj : Disjoint U T := Finset.disjoint_left.mpr fun x hx hy=>
      layout.only x (layout.sub (hU hx)) (look x hy) (seen x hx)
    have le := absent sym xs U T (hU.trans (layout.sub.trans inW.le))
      (hT.trans (layout.sub.trans inW.le)) disj first second
    have u := Nat.choose_le_choose 2 (show 14≤U.card by omega)
    have t := Nat.choose_le_choose 2 (show 14≤T.card by omega)
    exact (show 182≤Nat.choose 14 2+Nat.choose 14 2 by decide).trans ((Nat.add_le_add u t).trans le)
  exact hit.elim (pair L R left right) (pair R L right left)

theorem forty (L : Layout c b A B W Z) (left : 57≤A.card) (right : 56≤B.card)
    (stock : 39≤Z.card) (xs : List V) (inW : W=xs.toFinset) (sym : ∀ x y,c x y=c y x)
    (v : V) (hv : v∈W) (hit : hits c b B v) :
    105≤(missing (colourGraph c sym b)).edgeCountIn xs := by
  obtain ⟨U,hU,size,first,_⟩ := force L left (by omega) v hv hit
  have le := absent sym xs U ∅ (hU.trans (L.sub.trans inW.le)) (Finset.empty_subset _) (by simp)
    first (by simp [indep])
  have paid := Nat.choose_le_choose 2 (show 15≤U.card by omega)
  exact (show 105≤Nat.choose 15 2 by decide).trans (paid.trans ((Nat.le_add_right _ _).trans le))

#print axioms thirtyNine
#print axioms forty
end Erdos556External.C39Selection
