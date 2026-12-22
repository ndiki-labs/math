module
import all Erdos556External.TwoColourNucleusStability
import all Erdos556External.CliqueInsertion

/-! Private #556, Christian Hissibini. Necessary continuation of the odd
two-colour stability proof (NS Theorem 2, section 4.1). Actual vertex
lists and the at-most-one deletion are retained. The thin-side case is
proved explicitly, before using a complete opposite-colour cut.
-/
namespace Erdos556External.TwoColourStabilityCleaning
open Erdos556 Erdos556Splices DistinctRepresentatives
set_option autoImplicit false

theorem cycle_from_internal_edge {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (cut : ∀ x∈A,∀ y∈B,colour x y=c)
    (aRoom : m+1≤A.length) (bRoom : m≤B.length)
    (u v : Fin N) (uIn : u∈A) (vIn : v∈A) (different : u≠v) (edge : colour u v=c) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem uIn
  obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem vIn
  let P := BoolDomainTransport.label A
  let Q := BoolDomainTransport.label B
  let G := RamseyC9.colourGraph colour symmetric c
  obtain ⟨vertices,injective,rim⟩ := PathCyclePrimitives.cut_internal_edge_cycle two G P Q
    (BoolDomainTransport.label_injective A aND) (BoolDomainTransport.label_injective B bND)
    (fun i j => apart _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j => ⟨apart _ (List.getElem_mem _) _ (List.getElem_mem _),cut _ (List.getElem_mem _) _ (List.getElem_mem _)⟩)
    aRoom bRoom ⟨i,hi⟩ ⟨j,hj⟩
    (by intro same;have values := congrArg P same;exact different (atI.symm.trans (values.trans atJ)))
    (by change A[i]≠A[j] ∧ colour A[i] A[j]=c;rw [atI,atJ];exact ⟨different,edge⟩)
  exact ⟨vertices,injective,c,fun k => (rim k).2⟩

theorem clique_from_large_cut {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (palette : ∀ x∈A,∀ y∈A,x≠y → colour x y=c ∨ colour x y=d)
    (cut : ∀ x∈A,∀ y∈B,colour x y=d)
    (aRoom : m+1≤A.length) (bRoom : m≤B.length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ x∈A,∀ y∈A,x≠y → colour x y=c := by
  intro x hx y hy ne
  rcases palette x hx y hy ne with good|bad
  · exact good
  · exact False.elim (cycleFree (cycle_from_internal_edge two colour symmetric d A B aND bND apart cut aRoom bRoom x y hx hy ne bad))

theorem large_core_extension_cap {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (side core : List (Fin N)) (sideND : side.Nodup) (coreND : core.Nodup)
    (order : core.length=m+1)
    (clique : ∀ x∈core,∀ y∈core,x≠y → colour x y=c)
    (attach : ∀ x∈side,∀ z∈core,x≠z → colour x z=c)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : side.length≤2*m := by
  by_contra tooMany
  let outside := available side core
  have outsideND : outside.Nodup := sideND.filter _
  have away : ∀ x∈core,∀ y∈outside,x≠y := by
    intro x hx y hy equal
    exact ((mem_available y side core).mp hy).2 (equal ▸ hx)
  have budget := available_budget side core sideND
  have outsideRoom : m≤outside.length := by change side.length≤outside.length+core.length at budget;omega
  let u := core[0]'(by omega)
  let v := core[1]'(by omega)
  have uIn : u∈core := List.getElem_mem _
  have vIn : v∈core := List.getElem_mem _
  have different : u≠v := by
    intro same
    have impossible := coreND.eq_of_getElem_eq (by omega : 0<core.length) (by omega : 1<core.length) same
    omega
  have cut : ∀ x∈core,∀ y∈outside,colour x y=c := by
    intro x hx y hy
    exact (symmetric _ _).trans (attach y ((mem_available y side core).mp hy).1 x hx (away x hx y hy).symm)
  exact cycleFree (cycle_from_internal_edge two colour symmetric c core outside coreND outsideND away cut
    (by omega) outsideRoom u v uIn vIn different (clique u uIn v vIn different))

theorem clean_extensions {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3)
    (left right coreRight : List (Fin N)) (leftND : left.Nodup) (rightND : right.Nodup)
    (coreND : coreRight.Nodup) (coreInside : coreRight⊆right) (coreOrder : coreRight.length=m+1)
    (apart : ∀ x∈left,∀ y∈right,x≠y) (total : 3*m+2≤left.length+right.length)
    (palette : ∀ x∈left++right,∀ y∈left++right,x≠y → colour x y=c ∨ colour x y=d)
    (coreClique : ∀ x∈coreRight,∀ y∈coreRight,x≠y → colour x y=c)
    (rightAttach : ∀ x∈right,∀ z∈coreRight,x≠z → colour x z=c)
    (noMatching : ∀ u∈left,∀ v∈right,∀ x∈left,∀ y∈right,
      colour u v=c → colour x y=c → u=x ∨ v=y)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ S T : List (Fin N),(S++T).Nodup ∧ S⊆left ∧ T⊆right ∧
      left.length+right.length≤S.length+T.length+1 ∧
      m+1≤S.length ∧ m+1≤T.length ∧ S.length≤2*m ∧ T.length≤2*m ∧
      (∀ x∈S,∀ y∈S,x≠y → colour x y=c) ∧
      (∀ x∈T,∀ y∈T,x≠y → colour x y=c) ∧
      (∀ x∈S,∀ y∈T,colour x y=d) := by
  have rightCap := large_core_extension_cap two colour symmetric c right coreRight rightND coreND
    coreOrder coreClique rightAttach cycleFree
  have rightLarge : m+1≤right.length := by have h := coreND.length_le_of_subset coreInside;omega
  obtain ⟨S,T,sND,tND,sIn,tIn,_,tLoss,loss,cut⟩ := CutStarCleaning.clean_bicoloured_cut left right
    leftND rightND colour c d
    (fun x hx y hy => palette x (List.mem_append_left _ hx) y (List.mem_append_right _ hy) (apart x hx y hy)) noMatching
  have tUpper : T.length≤right.length := tND.length_le_of_subset tIn
  have sLarge : m+1≤S.length := by omega
  have tRoom : m≤T.length := by omega
  have stApart : ∀ x∈S,∀ y∈T,x≠y := fun x hx y hy => apart x (sIn hx) y (tIn hy)
  have sClique := clique_from_large_cut two colour symmetric c d S T sND tND stApart
    (fun x hx y hy ne => palette x (List.mem_append_left _ (sIn hx)) y (List.mem_append_left _ (sIn hy)) ne)
    cut sLarge tRoom cycleFree
  have sCap : S.length≤2*m := by
    have h := CliqueInsertion.clique_length_lt (by omega) S sND colour c sClique cycleFree
    omega
  have tLarge : m+1≤T.length := by omega
  have tClique := clique_from_large_cut two colour symmetric c d T S tND sND
    (fun x hx y hy => (stApart y hy x hx).symm)
    (fun x hx y hy ne => palette x (List.mem_append_right _ (tIn hx)) y (List.mem_append_right _ (tIn hy)) ne)
    (fun x hx y hy => (symmetric _ _).trans (cut y hy x hx)) tLarge (by omega) cycleFree
  have tCap : T.length≤2*m := by
    have h := CliqueInsertion.clique_length_lt (by omega) T tND colour c tClique cycleFree
    omega
  exact ⟨S,T,List.nodup_append.mpr ⟨sND,tND,stApart⟩,sIn,tIn,loss,sLarge,tLarge,sCap,tCap,sClique,tClique,cut⟩

#print axioms Erdos556External.TwoColourStabilityCleaning.cycle_from_internal_edge
#print axioms Erdos556External.TwoColourStabilityCleaning.clique_from_large_cut
#print axioms Erdos556External.TwoColourStabilityCleaning.large_core_extension_cap
#print axioms Erdos556External.TwoColourStabilityCleaning.clean_extensions
end Erdos556External.TwoColourStabilityCleaning
