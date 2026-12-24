module
public meta import Lean.PrivateName
import all Erdos556External.ThirdComponentCycle
import all Erdos556External.OddAdaptiveSmallCuts
import all Erdos556External.EvenThreeGroups
import all Erdos556External.VariableInitialRecruitment

/-! Christian Hissibini, private. Transport the three real groups
and their exact internal degree rows into the compressed-link cycle. -/
namespace Erdos556External.Odd104GroupCycle

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open EvenThreeGroups
open scoped Classical
set_option autoImplicit false

macro "threeGroupFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.EvenThreeGroups name.getId))

set_option maxHeartbeats 0 in
theorem cycle {m surplus : Nat} (large : 87≤m) (offset : 10≤surplus) (room : 2*surplus+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m surplus colour sym c)
    (groups : Groups (colourGraph colour sym c) K.vertices) (few : groups.removed.length≤30)
    (sorted : groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length)
    (d : Nat) (order : d=(K.vertices.length+3)/4+(surplus+1)-groups.removed.length)
    (positive : m-1≤d) (narrow : groups.last.length+5≤2*d) : MonochromaticCycle (2*m+1) colour := by
  classical
  let F := colourGraph colour sym c
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G := coreGraph K
  let E : V ↪ Fin (8*m+1) := ⟨Subtype.val,fun _ _ same=>Subtype.ext same⟩
  let lift (L : List (Fin (8*m+1))) (test : Fin (8*m+1)→Prop) : Finset V :=
    Finset.univ.filter (fun x=>x.val∈L ∧ test x.val)
  let part (L : List (Fin (8*m+1))) := lift L (fun _=>True)
  have mem (L : List (Fin (8*m+1))) (v : V) : v∈part L ↔ v.val∈L := by simp [part,lift]
  have projected (L : List (Fin (8*m+1))) (incl : L⊆K.vertices) (test : Fin (8*m+1)→Prop) :
      (lift L test).map E=L.toFinset.filter test := by
    ext x
    constructor
    · intro picked
      obtain ⟨v,hv,same⟩ := Finset.mem_map.mp picked
      change v.val=x at same
      have details := (Finset.mem_filter.mp hv).2
      rw [←same]
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr details.1,details.2⟩
    intro picked
    obtain ⟨plain,passed⟩ := Finset.mem_filter.mp picked
    have member := List.mem_toFinset.mp plain
    exact Finset.mem_map.mpr ⟨⟨x,incl member⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,member,passed⟩,rfl⟩
  have parts_card (L : List (Fin (8*m+1))) (nd : L.Nodup) (incl : L⊆K.vertices) :
      (part L).card=L.length := by
    have mapEquals := congrArg Finset.card (projected L incl (fun _=>True))
    simpa only [part,Finset.card_map,Finset.filter_true,List.toFinset_card_of_nodup nd] using mapEquals
  have actual_rows (L : List (Fin (8*m+1))) (nd : L.Nodup) (incl : L⊆K.vertices) (x : V) :
      ((part L).filter (G.Adj x)).card=F.degreeIn L x.val := by
    have identify : (part L).filter (G.Adj x)=lift L (F.Adj x.val) := by
      ext y
      change y∈(part L).filter (G.Adj x) ↔ y∈lift L (F.Adj x.val)
      simp only [Finset.mem_filter,mem,lift,Finset.mem_univ,true_and] <;> rfl
    rw [identify]
    have exactCount := congrArg Finset.card (projected L incl (F.Adj x.val))
    rw [Finset.card_map] at exactCount
    exact exactCount.trans (nd.card_eq_countP (P:=F.Adj x.val))
  have full : (groups.first++groups.removed++(groups.middle++groups.last)).Nodup :=
    groups.complete.nodup_iff.mpr K.distinct
  obtain ⟨leftND,rightND,_⟩ := List.nodup_append.mp full
  obtain ⟨ndA,ndX,_⟩ := List.nodup_append.mp leftND
  obtain ⟨ndB,ndC,_⟩ := List.nodup_append.mp rightND
  have hostA : groups.first⊆K.vertices := fun _ h=>groups.complete.subset (by simp [h])
  have hostB : groups.middle⊆K.vertices := fun _ h=>groups.complete.subset (by simp [h])
  have hostC : groups.last⊆K.vertices := fun _ h=>groups.complete.subset (by simp [h])
  have hostX : groups.removed⊆K.vertices := fun _ h=>groups.complete.subset (by simp [h])
  let A := part groups.first
  let B := part groups.middle
  let C := part groups.last
  let X := part groups.removed
  have cA : A.card=groups.first.length := parts_card _ ndA hostA
  have cB : B.card=groups.middle.length := parts_card _ ndB hostB
  have cC : C.card=groups.last.length := parts_card _ ndC hostC
  have cX : X.card=groups.removed.length := parts_card _ ndX hostX
  have degree (L W : List (Fin (8*m+1))) (nd : L.Nodup) (incl : L⊆K.vertices)
      (rewired : (L++groups.removed++W).Perm K.vertices)
      (noCross : ∀ x∈L,∀ y∈W,¬F.Adj x y) (x : V) (member : x∈part L) :
      d≤((part L).filter (G.Adj x)).card := by
    have counts := rewired.countP_eq (fun y=>decide (F.Adj x.val y))
    change F.degreeIn (L++groups.removed++W) x.val=F.degreeIn K.vertices x.val at counts
    rw [F.degreeIn_append,F.degreeIn_append,
      CutEdgeBudget.degree_zero F W x.val (noCross _ ((mem L x).mp member)),Nat.add_zero] at counts
    have minimum := K.minimum x.val x.property
    change (K.vertices.length+3)/4+(surplus+1)≤F.degreeIn K.vertices x.val at minimum
    have shift : F.degreeIn groups.removed x.val≤groups.removed.length := List.countP_le_length
    rw [actual_rows L nd incl x]
    omega
  have firstNo (x : Fin (8*m+1)) (hx : x∈groups.first) (y : Fin (8*m+1))
      (hy : y∈groups.middle++groups.last) : ¬F.Adj x y :=
    (List.mem_append.mp hy).elim (groups.first_middle x hx y) (groups.first_last x hx y)
  have middleNo (x : Fin (8*m+1)) (hx : x∈groups.middle) (y : Fin (8*m+1))
      (hy : y∈groups.first++groups.last) : ¬F.Adj x y := by
    rcases List.mem_append.mp hy with left | right
    · exact fun edge=>groups.first_middle y left x hx (F.symmetric edge)
    exact groups.middle_last x hx y right
  have lastNo (x : Fin (8*m+1)) (hx : x∈groups.last) (y : Fin (8*m+1))
      (hy : y∈groups.first++groups.middle) : ¬F.Adj x y := by
    rcases List.mem_append.mp hy with left | right
    · exact fun edge=>groups.first_last y left x hx (F.symmetric edge)
    exact fun edge=>groups.middle_last y right x hx (F.symmetric edge)
  have lastCover : (groups.last++groups.removed++(groups.first++groups.middle)).Perm K.vertices :=
    ((threeGroupFact% Erdos556External.EvenThreeGroups.swap_middle_last) groups).middle_cover
  have degA : ∀ x∈A,d≤(A.filter (G.Adj x)).card := degree _ _ ndA hostA groups.complete firstNo
  have degB : ∀ x∈B,d≤(B.filter (G.Adj x)).card := degree _ _ ndB hostB groups.middle_cover middleNo
  have degC : ∀ x∈C,d≤(C.filter (G.Adj x)).card := degree _ _ ndC hostC lastCover lastNo
  have size (L : List (Fin (8*m+1))) (some : L≠[]) (incl : L⊆K.vertices)
      (rows : ∀ x∈part L,d≤((part L).filter (G.Adj x)).card) : d+1≤(part L).card := by
    obtain ⟨x,whereX⟩ := List.exists_mem_of_ne_nil L some
    let v : V := ⟨x,incl whereX⟩
    have vIn := (mem L v).mpr whereX
    have inside : (part L).filter (G.Adj v) ⊆ (part L).erase v := by
      intro y member
      obtain ⟨inL,edge⟩ := Finset.mem_filter.mp member
      exact Finset.mem_erase.mpr ⟨fun equal=>G.irrefl (equal ▸ edge),inL⟩
    have number := Finset.card_le_card inside
    rw [Finset.card_erase_of_mem vIn] at number
    have pos := Finset.card_pos.mpr ⟨v,vIn⟩
    have low := rows v vIn
    omega
  have sizeA : d+1≤A.card := size _ groups.first_nonempty hostA degA
  have sizeB : d+1≤B.card := size _ groups.middle_nonempty hostB degB
  have trim := List.nodup_append.mp full
  have rest := List.nodup_append.mp trim.2.1
  have cleaning (v : V) (inA : v∈A) : v∉B ∧ v∉C := by
    have left := List.mem_append_left groups.removed ((mem _ v).mp inA)
    exact ⟨fun b=>trim.2.2 _ left _ (List.mem_append_left _ ((mem _ v).mp b)) rfl,
      fun c=>trim.2.2 _ left _ (List.mem_append_right _ ((mem _ v).mp c)) rfl⟩
  have other (v : V) (inB : v∈B) : v∉C :=
    fun c=>rest.2.2 _ ((mem _ v).mp inB) _ ((mem _ v).mp c) rfl
  have cover (v : V) : v∈A ∨ v∈B ∨ v∈C ∨ v∈X := by
    have place := groups.complete.symm.subset v.property
    simp only [List.mem_append] at place
    simp only [mem,A,B,C,X]
    tauto
  have noEdge (x : V) (hx : x∈A) (y : V) (hy : y∈B) : ¬G.Adj x y :=
    groups.first_middle x.val ((mem _ x).mp hx) y.val ((mem _ y).mp hy)
  have connected (S : Set V) (small : S.ncard<2) : (G.induce Sᶜ).Connected :=
    OddAdaptiveSmallCuts.connected_after_one large offset room absence K S (by omega)
  have built := ThirdComponentCycle.from_dense_parts large G A B C X d (by omega) positive
    sizeA sizeB (by omega) (by omega) (by omega) degA degB degC cleaning other cover noEdge connected
  exact VariableInitialRecruitment.cycle_to_colouring colour sym c K built

#print axioms cycle

end Erdos556External.Odd104GroupCycle
