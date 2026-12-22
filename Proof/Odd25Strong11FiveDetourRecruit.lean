module
public meta import Lean.PrivateName
import all CroppedUnorderedGapBudget
import all Even21FiveRecruitTight
import all Odd36FiveDetourScore
import all Odd36FiveDetourDense
import all Odd39FiveDetour
import all Even21StrongFiveDetourStock
import all Odd25Strong11FiveRecruitLeaf

namespace Erdos556External.Odd25Strong11FiveDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldFive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

macro "oldFiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "fanLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

set_option maxHeartbeats 2500000 in
theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (long : 14≤p) (stock : 32≤δ) (roof : p≤48)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤5,Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤5) := firstRows T h room
  let row (h : Nat) (room : h+3≤5) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤5) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤5) := fourSum (count h room)
  let u (i : Fin 6) := contacts P (Q.vertex i)
  let v (i : Fin 6) := contacts Q (Q.vertex i)
  have room0 : 0+3≤5 := by decide
  have room2 : 2+3≤5 := by decide
  have disjoint (h : Nat) (room : h+3≤5) (i j : Fin 4)
      (step : i.val+1=j.val) (z : Z) : ¬(row h room i z ∧ row h room j z) :=
    consecutive_disjoint G P Q apart detour h room i j step z
  by_contra! noFan
  have leftScore : score 0 room0≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 0 room0).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 0 room0) large)
  have split (h : Nat) (room : h+3≤5) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 2 room2
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 2+u 3+u 4+u 5+(v 2+v 3+v 4+v 5)+score 2 room2 at r
  have lp : u 0+u 1+u 2+u 3≤p+1 := by
    let U := Q.window (D:=3) ⟨0,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨0+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 0+u 1+u 2+u 3+(p+4)/5≤p+4 at paid
    omega
  have vBound (i : Fin 6) : v i≤5 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have rightScore : score 2 room2≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 2 room2).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 2 room2) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 2 room2) large)
  have rp : u 2+u 3+u 4+u 5≤p+1 := by
    let U := Q.window (D:=3) ⟨2,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 2+u 3+u 4+u 5+(p+4)/5≤p+4 at paid
    omega
  have all := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ h=>h)
  change (∑ j : Fin 6,u j)+(p+6)/7≤p+6 at all
  have wholeSaving : 2≤(p+6)/7 := by omega
  have centers : u 2+u 3≤p-3 := by
    let U := Q.window (D:=1) ⟨2,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=1) P U
      (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 2))={0,1} := by decide
    rw [full,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at paid
    change u 2+u 3+(p+2)/3≤p+2 at paid
    omega
  rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)] at all
  have repeatWindow (h : Nat) (room : h+3≤5)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 4) (ij : i<j) (z w : Z)
      (iz : row h room i z) (jz : row h room j z)
      (iw : row h room i w) (jw : row h room j w) : z=w := by
    by_cases near : i.val+1=j.val
    · exact (disjoint h room i j near z ⟨iz,jz⟩).elim
    by_contra different
    let sample (x : Fin 2) := if x=0 then z else w
    have finite (x : Fin 2) : x=0 ∨ x=1 := by omega
    have once : Function.Injective sample := by
      intro x y eq
      rcases finite x with rfl|rfl <;> rcases finite y with rfl|rfl
      · rfl
      · exact (different (by simpa [sample] using eq)).elim
      · exact (different (by simpa [sample] using eq.symm)).elim
      rfl
    apply none
    refine ⟨⟨i,j,by omega,sample,once,?_,?_⟩⟩
    · intro x
      rcases finite x with rfl|rfl
      · exact iz
      exact iw
    intro x
    rcases finite x with rfl|rfl
    · exact jz
    exact jw
  have localized (h : Nat) (room : h+3≤5)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 6) (sorted : i<j) (low : h ≤ i.val) (high : j.val≤h+3)
      (z w : Z) (iz : G.Adj (Q.vertex i) z.val.val) (jz : G.Adj (Q.vertex j) z.val.val)
      (iw : G.Adj (Q.vertex i) w.val.val) (jw : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have orderIJ : i.val < j.val := sorted
    let a : Fin 4 := ⟨i.val-h,by omega⟩
    let b : Fin 4 := ⟨j.val-h,by omega⟩
    have ai : (⟨h+a.val,by have t:=a.isLt; omega⟩ : Fin 6)=i := Fin.ext (by dsimp [a];omega)
    have bj : (⟨h+b.val,by have t:=b.isLt; omega⟩ : Fin 6)=j := Fin.ext (by dsimp [b];omega)
    have first (x : Z) (e : G.Adj (Q.vertex i) x.val.val) : row h room a x := by
      change G.Adj (Q.vertex ⟨h+a.val,_⟩) x.val.val
      rwa [ai]
    have last (x : Z) (e : G.Adj (Q.vertex j) x.val.val) : row h room b x := by
      change G.Adj (Q.vertex ⟨h+b.val,_⟩) x.val.val
      rwa [bj]
    exact repeatWindow h room none a b (by change i.val-h < j.val-h; omega) z w
      (first z iz) (last z jz) (first w iw) (last w jw)
  have withCommon (common : ∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)) :
      23≤(∑ i : Fin 6,v i)+v 2+v 3 := by
    obtain ⟨z,first,last⟩ := common
    have sparse : 2*(u 2+u 3)<p+6 := by
      by_contra! enough
      exact standard (CommonNeighborExtension.extend_through_common
        (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P (Q.vertex 2) (Q.vertex 3) (Q.vertex z)
        (fun e=>(by decide : (2:Fin 6)≠3) (Q.injective e))
        (fun i=>apart i 2) (fun i=>apart i 3) (fun i=>apart i z) first last.symm enough)
    rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)]
    omega
  have pLeft := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 2) (fun i=>apart i 2)
  have pRight := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3) (fun i=>apart i 3)
  change 2*u 2≤p+2 at pLeft
  change 2*u 3≤p+2 at pRight
  have weighted : 20≤(∑ i : Fin 6,v i)+v 2+v 3 := by
    rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)]
    omega
  have withoutCommon (no : ¬∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)) : v 2+v 3≤6 := by
    by_contra! enough
    exact no ((oldFive% Erdos556External.Odd39FiveDetour.common_of_seven) G Q (by
      change 7≤v 2+v 3
      omega))
  have lower : 13≤∑ i : Fin 6,v i := by
    by_cases common : ∃ z : Fin 6,G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)
    · have large := withCommon common
      omega
    have capped := withoutCommon common
    omega
  let M := Odd36FiveDetourMissing.missing G Q
  have capM := Odd36FiveDetourMissing.card_bound G Q
  change 2*M.card+(∑ i : Fin 6,v i)≤30 at capM
  have small : M.card≤8 := by omega
  have model (i : Fin 6) : Odd34FiveGraph.modelDegree M i=v i := Odd34FiveGraph.degree_agrees G Q i
  have modeled : Odd34FiveGraph.total M=∑ i : Fin 6,v i := Finset.sum_congr rfl (fun i _=>model i)
  have sameCommon : Odd34FiveGraph.common M ↔ ∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z) := by
    unfold Odd34FiveGraph.common
    constructor <;> rintro ⟨z,x,y⟩
    · exact ⟨z,(Odd34FiveGraph.graph_agrees G Q 2 z).mp x,(Odd34FiveGraph.graph_agrees G Q 3 z).mp y⟩
    exact ⟨z,(Odd34FiveGraph.graph_agrees G Q 2 z).mpr x,(Odd34FiveGraph.graph_agrees G Q 3 z).mpr y⟩
  have room1 : 1+3≤5 := by decide
  have m := split 1 room1
  change 4*δ≤u 1+u 2+u 3+u 4+(v 1+v 2+v 3+v 4)+score 1 room1 at m
  have middleScore : score 1 room1≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 1 room1).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 1 room1) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 1 room1) large)
  have mp : u 1+u 2+u 3+u 4≤p+1 := by
    let U := Q.window (D:=3) ⟨1,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨1+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 1+u 2+u 3+u 4+(p+4)/5≤p+4 at paid
    omega
  have screened : Even21FiveDetourStock.Screen M := by
    unfold Even21FiveDetourStock.Screen
    simp only [model,modeled]
    exact ⟨by omega,by omega,by omega,weighted,
      fun near=>withCommon (sameCommon.mp near),
      fun far=>withoutCommon (fun yes=>far (sameCommon.mpr yes))⟩
  have noRepeat (h : Fin 6) (allowed : h.val≤2) (i j : Fin 6)
      (ordered : i<j) (low : h.val ≤ i.val) (high : j.val ≤ h.val+3)
      (z w : Z) (zi : G.Adj (Q.vertex i) z.val.val) (zj : G.Adj (Q.vertex j) z.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have room : h.val+3≤5 := by omega
    exact localized h.val room (fun many=>(noFan h.val room).false (Classical.choice many))
      i j ordered low high z w zi zj wi wj
  have badLeaf := Even21StrongFiveDetourStock.impossible_or_leaf G minimum (by omega) (by omega) long P Q apart standard detour
    small screened noRepeat
  have nearRepeat (i j : Fin 6) (ordered : i<j) (near : j.val ≤ i.val+3) (z w : Z)
      (zi : G.Adj (Q.vertex i) z.val.val) (zj : G.Adj (Q.vertex j) z.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) : z=w := by
    let h : Fin 6 := ⟨min i.val 2,by omega⟩
    have allowed : h.val≤2 := by change min i.val 2≤2; exact min_le_right ..
    have low : h.val ≤ i.val := by change min i.val 2 ≤ i.val; exact min_le_left ..
    have high : j.val ≤ h.val+3 := by change j.val ≤ min i.val 2+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered low high z w zi zj wi wj
  rcases badLeaf with leaf|tight|extra
  · exact Odd25Strong11FiveRecruitLeaf.exclude G minimum margin stock long roof P Q apart standard detour leaf nearRepeat
  · exact Even21FiveRecruitTight.exclude G minimum (by omega) long P Q apart standard detour tight nearRepeat
  exact Even21FiveRecruitTight.exclude_extra G minimum (by omega) long P Q apart standard detour extra

#print axioms recruit
end Erdos556External.Odd25Strong11FiveDetourRecruit
