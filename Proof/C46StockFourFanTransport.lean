module
import all Odd35LowPhysical
import all Odd35FourFanData

namespace Erdos556External.C46StockFourFanTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowData Odd35LowPhysical Odd35LocalRoute Odd35FourFanData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (stock : 38≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (M : Model) (physical : ∀ i j : Fin 7,graph M i j=true ↔ G.Adj (labels b c i) (labels b c j))
    (result : (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R)) : False := by
  classical
  let label := labels b c
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last : label 4=Q.vertex 4 := label_last b c
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 4
      first last route (fun i j=>graph M i j=true) certified (fun i j=>(physical i j).mp))
  let W := R.payload
  obtain ⟨rowNodup,subset,walk,shares⟩ := verified
  obtain ⟨support,numerical⟩ := fit
  have blocked (i j : Fin 7) (hit : G.Adj (label i) (label j)) :
      graph M i j=true := (physical i j).mpr hit
  have knownEdges (i j : Fin 7) (hit : allowed R i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := (physical edge.1 edge.2).mp (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let k := W.rows.length
  let row (i : Fin k) : Outside P := ⟨label (W.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective W.atRow := by
    intro a d eq
    apply Fin.ext
    exact rowNodup.eq_of_getElem_eq a.isLt d.isLt eq
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (z : Exterior P Q apart) (zb : z≠b) (zc : z≠c)
      (left : G.Adj (row i).val z.val.val) (right : G.Adj (row j).val z.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim z.val.val label
    have avoidsZ (x : Fin 7) : label x≠z.val.val := by
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ x
      · intro a different
        apply z.property a
        apply Subtype.ext
        change Q.vertex a=z.val.val
        simpa [label,labels] using different
      intro a same
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · have tag : label (Fin.natAdd 5 (0:Fin 2))=b.val.val := by
          dsimp only [label,labels]
          rw [Fin.append_right]
          rfl
        exact zb (Subtype.ext (Subtype.ext (same.symm.trans tag)))
      have tag : label (Fin.natAdd 5 (1:Fin 2))=c.val.val := by
        dsimp only [label,labels]
        rw [Fin.append_right]
        rfl
      exact zc (Subtype.ext (Subtype.ext (same.symm.trans tag)))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Fin 7)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact z.val.property a
      | some x => exact avoided a x
    have route := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shares _ (rowMem i)) _ (rowMem j))
      (fun hit=>differentRows (rowIdentity hit))
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some (4)) first last
      (W.openAt (W.atRow i) (W.atRow j)) (gain R (W.atRow i) (W.atRow j)) route ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownEdges x y edge
  let n := W.carrier.length-1
  have inside (i : Fin k) : W.atRow i∈W.carrier :=
    List.contains_iff_mem.mp (List.all_eq_true.mp subset _ (rowMem i))
  have size : W.carrier.length=n+1 := by
    have positive : 0<W.carrier.length := by
      have big : 0<W.rows.length := by
        change 0<R.payload.rows.length
        rcases numerical with ⟨h,_⟩|⟨h,_⟩ <;> omega
      have t := inside ⟨0,big⟩
      obtain ⟨i, _⟩ := List.mem_iff_get.mp t
      exact Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  have lengthTag : R.payload.carrier.length=n+1 := size
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 W.carrier
    (fun i j=>allowed R i j=true) walk knownEdges n size
  have atCarrier (i : Fin k) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 W.carrier j.val)=label (W.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos W.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  choose embedding positions using atCarrier
  have injective : Function.Injective embedding := by
    intro i j eq
    apply rowIdentity
    apply once
    exact (positions i).symm.trans ((congrArg T.vertex eq).trans (positions j))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have payP := Odd35LocalAccounting.pathBudget G P T disjointT standard embedding injective
  simp only [positions] at payP
  have charge := Odd35LocalAccounting.charge G minimum P Q apart row b c different shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  rcases numerical with ⟨length,carrierBound⟩|⟨length,enough⟩
  · have each (i : Fin k) : contacts Q (row i).val≤5 := by
      exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    have eB := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val b.val.val}→Fin k))
      Subtype.val_injective
    have eC := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val c.val.val}→Fin k))
      Subtype.val_injective
    rw [Fintype.card_fin] at eB eC
    have len : k=5 := length
    have full := congrArg (fun a : Nat=>a*δ) len
    have sumWidth := congrArg (fun a : Nat=>a*5) len
    omega
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 5 // graph M (W.atRow i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // graph M (W.atRow i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤costExtra M R j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // graph M (W.atRow i) (extTag 4 j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,label,labels,extTag,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have full := congrArg (fun a : Nat=>a*δ) (show k=4 from length)
  omega

#print axioms exclude
end Erdos556External.C46StockFourFanTransport
