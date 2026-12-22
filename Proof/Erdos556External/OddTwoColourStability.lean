module
import all Erdos556External.TwoColourStabilityCleaning

/-! Private #556, Christian Hissibini. Source: Nikiforov--Schelp,
Cycles and Stability, arXiv math/0602627v2, section 4.1 (odd Theorem 2).
Only the domain used in r85 is claimed: m>=6, actual host order>=3m+2.
The consecutive-cycle upper bound and the nucleus are proved/recruited,
not supplied. The whole host is partitioned into two actual cliques and
an actual omitted list of length at most one. No master Ramsey claim.
-/
namespace Erdos556External.OddTwoColourStability
open Erdos556 DistinctRepresentatives
set_option autoImplicit false

structure Partition {N : Nat} (m : Nat) (colour : EdgeColouring N)
    (insideColour cutColour : Fin 3) (host : List (Fin N)) where
  left : List (Fin N)
  right : List (Fin N)
  omitted : List (Fin N)
  distinct : ((left++right)++omitted).Nodup
  covers : ∀ x,x∈host ↔ x∈(left++right)++omitted
  order : host.length=left.length+right.length+omitted.length
  fewOmitted : omitted.length≤1
  leftLower : m+1≤left.length
  rightLower : m+1≤right.length
  leftUpper : left.length≤2*m
  rightUpper : right.length≤2*m
  leftClique : ∀ x∈left,∀ y∈left,x≠y → colour x y=insideColour
  rightClique : ∀ x∈right,∀ y∈right,x≠y → colour x y=insideColour
  cut : ∀ x∈left,∀ y∈right,colour x y=cutColour

private theorem complete_partition {N m : Nat} (colour : EdgeColouring N) (c d : Fin 3)
    (host S T : List (Fin N)) (hostND : host.Nodup) (joinedND : (S++T).Nodup)
    (sIn : S⊆host) (tIn : T⊆host) (loss : host.length≤S.length+T.length+1)
    (sLower : m+1≤S.length) (tLower : m+1≤T.length)
    (sUpper : S.length≤2*m) (tUpper : T.length≤2*m)
    (sClique : ∀ x∈S,∀ y∈S,x≠y → colour x y=c)
    (tClique : ∀ x∈T,∀ y∈T,x≠y → colour x y=c)
    (cut : ∀ x∈S,∀ y∈T,colour x y=d) :
    Nonempty (Partition m colour c d host) := by
  let omitted := available host (S++T)
  have omittedND : omitted.Nodup := hostND.filter _
  have joinedIn : S++T⊆host := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => sIn h) (fun h => tIn h)
  have away : ∀ x∈S++T,∀ y∈omitted,x≠y := by
    intro x hx y hy equal
    exact ((mem_available y host (S++T)).mp hy).2 (equal ▸ hx)
  have allND : ((S++T)++omitted).Nodup := List.nodup_append.mpr ⟨joinedND,omittedND,away⟩
  have cover : ∀ x,x∈host ↔ x∈(S++T)++omitted := by
    intro x
    constructor
    · intro hx
      by_cases kept : x∈S++T
      · exact List.mem_append_left _ kept
      · exact List.mem_append_right _ ((mem_available x host (S++T)).mpr ⟨hx,kept⟩)
    · intro hx
      rcases List.mem_append.mp hx with kept|removed
      · exact joinedIn kept
      · exact ((mem_available x host (S++T)).mp removed).1
  have lower := hostND.length_le_of_subset (fun x hx => (cover x).mp hx)
  have upper := allND.length_le_of_subset (fun x hx => (cover x).mpr hx)
  simp only [List.length_append] at lower upper
  exact ⟨{
    left := S
    right := T
    omitted := omitted
    distinct := allND
    covers := cover
    order := by omega
    fewOmitted := by omega
    leftLower := sLower
    rightLower := tLower
    leftUpper := sUpper
    rightUpper := tUpper
    leftClique := sClique
    rightClique := tClique
    cut := cut }⟩

private theorem from_actual_nucleus {N m : Nat} (six : 6≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3) (different : c≠d)
    (host : List (Fin N)) (hostND : host.Nodup) (size : 3*m+2≤host.length)
    (P : Fin m → Fin N) (Q : Fin (m+1) → Fin N)
    (pi : Function.Injective P) (qi : Function.Injective Q)
    (pIn : ∀ i,P i∈host) (qIn : ∀ i,Q i∈host) (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=c)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=c)
    (cut : ∀ i j,colour (P i) (Q j)=d)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (Partition m colour c d host) := by
  obtain ⟨left,right,nd,cover,total,pLeft,qRight,_,rightAttach,noMatching⟩ :=
    TwoColourNucleusStability.extend_actual_nucleus (by omega) colour symmetric c d different host hostND
      P Q pi qi pIn qIn apart pClique qClique cut palette cycleFree
  let core := List.ofFn Q
  have coreND : core.Nodup := List.nodup_ofFn.mpr qi
  have coreIn : core⊆right := by
    intro x hx
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hx
    exact equal ▸ qRight i
  have clique : ∀ x∈core,∀ y∈core,x≠y → colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,ix⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,jy⟩ := List.mem_ofFn.mp hy
    rw [←ix,←jy]
    exact qClique i j (fun same => ne (ix.symm.trans ((congrArg Q same).trans jy)))
  have attaches : ∀ x∈right,∀ z∈core,x≠z → colour x z=c := by
    intro x hx z hz ne
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hz
    rw [←equal] at ne ⊢
    exact rightAttach x hx i ne
  have sidesApart := (List.nodup_append.mp nd).2.2
  obtain ⟨S,T,stND,sIn,tIn,loss,sLower,tLower,sUpper,tUpper,sClique,tClique,actualCut⟩ :=
    TwoColourStabilityCleaning.clean_extensions (by omega) colour symmetric c d left right core
      (List.nodup_append.mp nd).1 (List.nodup_append.mp nd).2.1 coreND coreIn (by simp [core])
      sidesApart (by omega)
      (fun x hx y hy ne => palette x ((cover x).mpr hx) y ((cover y).mpr hy) ne)
      clique attaches noMatching cycleFree
  exact complete_partition colour c d host S T hostND stND
    (fun x hx => (cover x).mpr (List.mem_append_left _ (sIn hx)))
    (fun x hx => (cover x).mpr (List.mem_append_right _ (tIn hx)))
    (by omega) sLower tLower sUpper tUpper sClique tClique actualCut

theorem recruit {N m : Nat} (six : 6≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3) (different : c≠d)
    (host : List (Fin N)) (distinct : host.Nodup) (size : 3*m+2≤host.length)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (Partition m colour c d host) ∨ Nonempty (Partition m colour d c host) := by
  obtain ⟨P,Q,pi,qi,pIn,qIn,apart,configuration⟩ :=
    NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper (by omega)
      (AlternatingCycleWindow.upper_of_six six) host distinct (by omega) colour symmetric c d palette cycleFree
  rcases configuration with ⟨pClique,qClique,cut⟩|⟨pClique,qClique,cut⟩
  · exact Or.inl (from_actual_nucleus six colour symmetric c d different host distinct size
      P Q pi qi pIn qIn apart pClique qClique cut palette cycleFree)
  · exact Or.inr (from_actual_nucleus six colour symmetric d c different.symm host distinct size
      P Q pi qi pIn qIn apart pClique qClique cut (fun x hx y hy ne => (palette x hx y hy ne).symm) cycleFree)

private theorem contact_from_full_clique {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3)
    (side : List (Fin N)) (nd : side.Nodup) (order : side.length=2*m)
    (clique : ∀ x∈side,∀ y∈side,x≠y → colour x y=c)
    (q : Fin N) (outside : q∉side)
    (palette : ∀ x∈side,colour q x=c ∨ colour q x=d)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ x∈side,colour q x=d := by
  classical
  by_contra absent
  have attaches : ∀ x∈side,colour q x=c := by
    intro x hx
    exact (palette x hx).resolve_right (fun edge => absent ⟨x,hx,edge⟩)
  have wholeClique : ∀ x∈q::side,∀ y∈q::side,x≠y → colour x y=c := by
    intro x hx y hy ne
    rcases List.mem_cons.mp hx with xq|xs
    · subst x
      rcases List.mem_cons.mp hy with yq|ys
      · exact False.elim (ne yq.symm)
      · exact attaches y ys
    · rcases List.mem_cons.mp hy with yq|ys
      · subst y
        exact (symmetric _ _).trans (attaches x xs)
      · exact clique x xs y ys ne
  exact cycleFree (CliqueInsertion.clique_exact_cycle (by omega) (q::side)
    (List.nodup_cons.mpr ⟨outside,nd⟩) (by simp only [List.length_cons];omega) colour c wholeClique)

private theorem close_large_partition {N m : Nat} (two : 2≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3)
    (host : List (Fin N)) (size : 4*m+1≤host.length)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d)
    (p : Partition m colour c d host)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : False := by
  have orders : p.left.length=2*m ∧ p.right.length=2*m ∧ p.omitted.length=1 := by
    have a:=p.leftUpper;have b:=p.rightUpper;have e:=p.fewOmitted;have t:=p.order
    omega
  let q := p.omitted[0]'(by omega)
  have qIn : q∈p.omitted := List.getElem_mem _
  have qHost : q∈host := (p.covers q).mpr (List.mem_append_right _ qIn)
  have keptND : (p.left++p.right).Nodup := (List.nodup_append.mp p.distinct).1
  have away : ∀ x∈p.left++p.right,x≠q :=
    fun x hx => (List.nodup_append.mp p.distinct).2.2 x hx q qIn
  have lIn : p.left⊆host := fun x hx => (p.covers x).mpr
    (List.mem_append_left _ (List.mem_append_left _ hx))
  have rIn : p.right⊆host := fun x hx => (p.covers x).mpr
    (List.mem_append_left _ (List.mem_append_right _ hx))
  have qOutLeft : q∉p.left := fun hx => away q (List.mem_append_left _ hx) rfl
  have qOutRight : q∉p.right := fun hx => away q (List.mem_append_right _ hx) rfl
  obtain ⟨u,uIn,first⟩ := contact_from_full_clique two colour symmetric c d p.left
    (List.nodup_append.mp keptND).1 orders.1 p.leftClique q qOutLeft
    (fun x hx => palette q qHost x (lIn hx) (fun equal => qOutLeft (equal.symm ▸ hx))) cycleFree
  obtain ⟨v,vIn,last⟩ := contact_from_full_clique two colour symmetric c d p.right
    (List.nodup_append.mp keptND).2.1 orders.2.1 p.rightClique q qOutRight
    (fun x hx => palette q qHost x (rIn hx) (fun equal => qOutRight (equal.symm ▸ hx))) cycleFree
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem uIn
  obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem vIn
  let P := BoolDomainTransport.label p.left
  let Q := BoolDomainTransport.label p.right
  let G := RamseyC9.colourGraph colour symmetric d
  obtain ⟨vertices,injective,rim⟩ := PathCyclePrimitives.opposite_attachment_cycle two G P Q
    (BoolDomainTransport.label_injective p.left (List.nodup_append.mp keptND).1)
    (BoolDomainTransport.label_injective p.right (List.nodup_append.mp keptND).2.1)
    (fun i j => (List.nodup_append.mp keptND).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j => ⟨(List.nodup_append.mp keptND).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _),
      p.cut _ (List.getElem_mem _) _ (List.getElem_mem _)⟩)
    (by omega) (by omega) q
    (fun i => away _ (List.mem_append_left _ (List.getElem_mem _)))
    (fun j => away _ (List.mem_append_right _ (List.getElem_mem _))) ⟨i,hi⟩ ⟨j,hj⟩
    (by change q≠p.left[i] ∧ colour q p.left[i]=d;rw [atI];exact ⟨fun equal => qOutLeft (equal.symm ▸ uIn),first⟩)
    (by change p.right[j]≠q ∧ colour p.right[j] q=d;rw [atJ];exact ⟨fun equal => qOutRight (equal ▸ vIn),(symmetric _ _).trans last⟩)
  exact cycleFree ⟨vertices,injective,d,fun k => (rim k).2⟩

theorem cycle_on_two_coloured_list {N m : Nat} (six : 6≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3) (different : c≠d)
    (host : List (Fin N)) (distinct : host.Nodup) (size : 4*m+1≤host.length)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_contra cycleFree
  rcases recruit six colour symmetric c d different host distinct (by omega) palette cycleFree with first|second
  · obtain ⟨p⟩ := first
    exact close_large_partition (by omega) colour symmetric c d host size palette p cycleFree
  · obtain ⟨p⟩ := second
    exact close_large_partition (by omega) colour symmetric d c host size
      (fun x hx y hy ne => (palette x hx y hy ne).symm) p cycleFree

#check Erdos556External.OddTwoColourStability.recruit
#print axioms Erdos556External.OddTwoColourStability.recruit
#check Erdos556External.OddTwoColourStability.cycle_on_two_coloured_list
#print axioms Erdos556External.OddTwoColourStability.cycle_on_two_coloured_list
end Erdos556External.OddTwoColourStability
