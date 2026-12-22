module
import all Erdos556External.BipartiteJacksonRows

/-! Christian Hissibini. Physically realise the three cycle edits
used for the exterior-neighbourhood count in Jackson's short range. -/
namespace Erdos556External.BipartiteJacksonExterior

open SimpleGraph Erdos556 BipartiteJacksonCyclePositions BipartiteJacksonCycleEdits
open BipartiteJacksonRows BipartiteJacksonConsumer
open BipartiteDisconnectedGRS (Part)
set_option autoImplicit false
universe u

private theorem different_part {V : Type u} {part : V → Bool}
    (x : Part part false) (y : Part part true) : x.val≠y.val := by
  intro same
  have impossible := congrArg part same
  rw [x.property,y.property] at impossible
  cases impossible

theorem owner_disjoint {V : Type u} [Fintype V] {part : V → Bool} {G : SimpleGraph V}
    {q : Nat} (C : PairedCycle G part q) (longest : ¬HasCycle G (2*q+2))
    (x : Part part false) (outsideX : ∀ i,C.left i≠x) (i : Fin q)
    (contact : G.Adj x.val (C.right i).val) (y : Part part true)
    (outsideY : ∀ j,C.right j≠y) (adjX : G.Adj x.val y.val)
    (adjCycle : G.Adj (C.left i).val y.val) : False := by
  have iLt := i.isLt
  let place : Fin (2*q) := ⟨2*i.val,by omega⟩
  have next : Erdos556.next place=⟨2*i.val+1,by omega⟩ := by
    apply Fin.ext
    change (2*i.val+1)%(2*q)=2*i.val+1
    exact Nat.mod_eq_of_lt (by omega)
  apply longest
  apply extend_edge G (by omega) C.vertices C.unique C.rim place
    (C.left_external x outsideX) (C.right_external y outsideY) (different_part x y)
    contact.symm adjX
  rw [next]
  exact adjCycle.symm

theorem successors_disjoint {V : Type u} [Fintype V] {part : V → Bool} {G : SimpleGraph V}
    {q : Nat} (C : PairedCycle G part q) (longest : ¬HasCycle G (2*q+2))
    (x : Part part false) (outsideX : ∀ i,C.left i≠x)
    {i j : Fin q} (different : i≠j)
    (hitI : G.Adj x.val (C.right i).val) (hitJ : G.Adj x.val (C.right j).val)
    (y : Part part true) (outsideY : ∀ j,C.right j≠y)
    (adjI : G.Adj (C.left i).val y.val) (adjJ : G.Adj (C.left j).val y.val) : False := by
  have make (i j : Fin q) (order : i.val<j.val)
      (hitI : G.Adj x.val (C.right i).val) (hitJ : G.Adj x.val (C.right j).val)
      (adjI : G.Adj (C.left i).val y.val) (adjJ : G.Adj (C.left j).val y.val) : False := by
    let b : Fin (2*q) := ⟨2*i.val,by have := i.isLt;omega⟩
    let offset := 2*(j.val-i.val)
    have bPos : 0<offset := by dsimp only [offset];omega
    have bRoom : offset+1<2*q := by dsimp only [offset];have := j.isLt;omega
    let R := rotated C.vertices b
    have slot0 : R ⟨0,by omega⟩=(C.right i).val :=
      rotated_slot C.vertices b ⟨0,by omega⟩ (by dsimp only [b];have := i.isLt;omega)
    have slot1 : R ⟨1,by omega⟩=(C.left i).val :=
      rotated_slot C.vertices b ⟨1,by omega⟩ (by dsimp only [b];have := i.isLt;omega)
    have slotJ : R ⟨offset,by omega⟩=(C.right j).val := by
      change rotated C.vertices b ⟨offset,by omega⟩=_
      rw [rotated_slot C.vertices b ⟨offset,by omega⟩
        (by change 2*i.val+offset<2*q;dsimp only [offset];have := j.isLt;omega)]
      apply congrArg C.vertices
      apply Fin.ext
      change 2*i.val+offset=2*j.val
      dsimp only [offset]
      omega
    have slotJ' : R ⟨offset+1,bRoom⟩=(C.left j).val := by
      change rotated C.vertices b ⟨offset+1,bRoom⟩=_
      rw [rotated_slot C.vertices b ⟨offset+1,bRoom⟩
        (by change 2*i.val+(offset+1)<2*q;dsimp only [offset];have := j.isLt;omega)]
      apply congrArg C.vertices
      apply Fin.ext
      change 2*i.val+(offset+1)=2*j.val+1
      dsimp only [offset]
      omega
    apply longest
    exact extend_two_edges G R (rotated_once C.unique b) (rotated_rim C.rim b) offset bPos bRoom
      (fun t => C.left_external x outsideX _) (fun t => C.right_external y outsideY _)
      (different_part x y)
      (by simpa only [slot0] using hitI) (by simpa only [slotJ] using hitJ)
      (by simpa only [slot1] using adjI.symm) (by simpa only [slotJ'] using adjJ.symm)
  have values : i.val≠j.val := fun equal => different (Fin.ext equal)
  by_cases order : i.val<j.val
  · exact make i j order hitI hitJ adjI adjJ
  exact make j i (by omega) hitJ hitI adjJ adjI

theorem zero_contact_impossible {V : Type u} [Fintype V] {part : V → Bool} {G : SimpleGraph V}
    [DecidableRel G.Adj] {q k : Nat} (large : 2≤q)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (upper : 2+Fintype.card (Part part true)≤2*k)
    (high : ∀ x : Part part false,k≤G.degree x.val)
    (C : PairedCycle G part q) (longest : ¬HasCycle G (2*q+2))
    (x : Part part false) (outsideX : ∀ i,C.left i≠x)
    (no : ∀ i,¬G.Adj x.val (C.right i).val) : False := by
  classical
  let L := C.left ⟨0,by omega⟩
  let R := C.left ⟨1,by omega⟩
  have leftTwo := common_two G proper upper high x L
  have rightTwo := common_two G proper upper high x R
  obtain ⟨y,yIn⟩ := Finset.card_pos.1 (by omega : 0<(row G x∩row G L).card)
  have remaining : 0<((row G x∩row G R).erase y).card := by
    by_cases member : y∈row G x∩row G R
    · rw [Finset.card_erase_of_mem member]
      omega
    · rw [Finset.erase_eq_of_notMem member]
      omega
  obtain ⟨z,zIn⟩ := Finset.card_pos.1 remaining
  obtain ⟨zDifferent,zEdges⟩ := Finset.mem_erase.1 zIn
  have adjXY := (mem_row G x y).1 (Finset.mem_inter.1 yIn).1
  have adjLY := (mem_row G L y).1 (Finset.mem_inter.1 yIn).2
  have adjXZ := (mem_row G x z).1 (Finset.mem_inter.1 zEdges).1
  have adjRZ := (mem_row G R z).1 (Finset.mem_inter.1 zEdges).2
  have outsideY (i : Fin q) : C.right i≠y := fun h => no i (h.symm ▸ adjXY)
  have outsideZ (i : Fin q) : C.right i≠z := fun h => no i (h.symm ▸ adjXZ)
  exact longest (extend_past_one G (by omega) C.vertices C.unique C.rim
    (C.right_external y outsideY) (C.left_external x outsideX) (C.right_external z outsideZ)
    (Ne.symm (different_part x y)) (different_part x z)
    (fun same => zDifferent (Subtype.ext same.symm))
    adjLY adjXY.symm adjXZ adjRZ.symm)

#check owner_disjoint
#print axioms owner_disjoint
#check successors_disjoint
#print axioms successors_disjoint
#check zero_contact_impossible
#print axioms zero_contact_impossible

end Erdos556External.BipartiteJacksonExterior
