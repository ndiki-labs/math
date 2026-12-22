module
import all C20Q3FanData
import all C20Q3FanAcquire
import all C32DetachedRowCharge
import all Odd34FanPhysical

namespace Erdos556External.C20Q3FanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData Odd34FanPhysical C36ThreeFanData
open C20Q3FanData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

private def triple {α : Type u} (b c z : α) (i : Fin 3) : α :=
  if i=0 then b else if i=1 then c else z

private theorem triple_inj {α : Type u} (b c z : α) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (triple b c z) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all [triple]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 14≤δ) (credit : 20≤δ+surplus) (long : 14≤p) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (E : Edges) (geometry : ∀ i j,link E i j ↔ G.Adj (labels b c i) (labels b c j))
    (catalog : Choice E) : False := by
  classical
  rcases catalog with ⟨L,route⟩|catalog
  · exact detour (Odd35LocalRoute.extend G P Q (labels b c) (labels_inj b c different)
      (away b c) 0 3 (label_first b c) (label_last b c) L (link E) route
        (fun i j=>(geometry i j).mp))
  obtain ⟨z,zb,zc,anchor⟩ := C20Q3FanAcquire.recruit G minimum stock roof P Q apart standard b c
  let F : Finset (Fin 6) := Finset.univ.filter (fun i=>G.Adj (labels b c i) z.val.val)
  have hits (i : Fin 6) : i∈F ↔ G.Adj (labels b c i) z.val.val := by simp [F]
  have hit : 0∈F ∨ 3∈F := by
    rw [hits,hits]
    exact anchor
  let M : Model := ⟨E,F⟩
  let tags := triple b c z
  have tagsInj := triple_inj b c z different zb zc
  let label : Fin 7→V := Fin.append Q.vertex (fun k : Fin 3=>(tags k).val.val)
  have first : label 0=Q.vertex 0 := rfl
  have last : label 3=Q.vertex 3 := rfl
  have extra : label 6=z.val.val := rfl
  have renamed (i : Fin 6) : label (Fin.castAdd 1 i)=labels b c i := by fin_cases i <;> rfl
  have fresh (i : Fin 6) : labels b c i≠z.val.val := by
    refine Fin.addCases (m:=4) (n:=2) ?_ ?_ i
    · intro j eq
      apply z.property j
      rw [labels,Fin.append_left] at eq
      exact Subtype.ext eq
    intro j eq
    rw [labels,Fin.append_right] at eq
    fin_cases j
    · exact zb (Subtype.ext (Subtype.ext eq.symm))
    exact zc (Subtype.ext (Subtype.ext eq.symm))
  have cases7 (i : Fin 7) : (∃ j : Fin 6,i=Fin.castAdd 1 j) ∨ i=6 := by
    by_cases h : i.val<6
    · exact .inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    exact .inr (Fin.ext (by have t := i.isLt;omega))
  have once : Function.Injective label := by
    intro i j eq
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed] at eq
      exact congrArg (Fin.castAdd 1) (labels_inj b c different eq)
    · rw [renamed,extra] at eq
      exact (fresh x eq).elim
    · rw [extra,renamed] at eq
      exact (fresh y eq.symm).elim
    rfl
  have avoided (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    rcases cases7 j with ⟨x,rfl⟩|rfl
    · rw [renamed]
      exact away b c i x
    exact z.val.property i
  have physical (i j : Fin 7) : graph M i j=true ↔ G.Adj (label i) (label j) := by
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed]
      simp only [graph,Fin.val_castAdd,x.isLt,y.isLt,dite_true,decide_eq_true_eq]
      exact geometry x y
    · rw [renamed,extra]
      simp [graph,M,x.isLt,hits]
    · rw [extra,renamed]
      rw [G.adj_comm]
      simp [graph,M,y.isLt,hits]
    rw [extra]
    simp [graph]
  have result := catalog F hit
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 3
      first last route (fun i j=>graph M i j=true) certified (fun i j=>(physical i j).mp))
  obtain ⟨rowLength,rowNodup,subset,walk,shares⟩ := verified
  obtain ⟨support,small,numerical⟩ : Fits M R := fit
  have knownEdges (i j : Fin 7) (hit : R.allowed i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := (physical _ _).mp (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let row (i : Fin 5) : Outside P := ⟨label (R.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective R.atRow :=
    Odd35LocalRoute.injective 0 R.rows rowLength rowNodup
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 7) : label x≠w.val.val := by
      refine Fin.addCases (m:=4) (n:=3) ?_ ?_ x
      · intro a
        simp only [label,Fin.append_left]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      simp only [label,Fin.append_right]
      exact fun eq=>awayTags a (Subtype.ext (Subtype.ext eq.symm))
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
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some 3) first last
      (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)) (shares i j differentRows) ?_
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
  let n := R.carrier.length-1
  have inside (i : Fin 4) : R.atRow (i.castAdd 1)∈R.carrier :=
    List.contains_iff_mem.mp (subset i)
  have size : R.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have positive := Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 R.carrier
    (fun i j=>R.allowed i j=true) walk knownEdges n size
  have atAny (i : Fin 5) (member : R.atRow i∈R.carrier) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp member
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 R.carrier j.val)=label (R.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos R.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  have atCarrier (i : Fin 4) : ∃ j : Fin (n+1),T.vertex j=(row (i.castAdd 1)).val :=
    atAny _ (inside i)
  choose placement positions using atCarrier
  have injective : Function.Injective placement := by
    intro i j eq
    apply Fin.ext
    exact congrArg (fun x : Fin 5=>x.val) (rowIdentity (once
      ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j)))))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have countQ (i : Fin 5) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} := by
    let embed (j : {j : Fin 4 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} :=
      ⟨j.val,(physical _ _).mpr (by simpa only [row,label,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 3) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤costTag M R j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true} :=
      ⟨i.val,(physical _ _).mpr (by simpa only [row,tags,label,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _=>countExt j)
  have saving := shift_le p R.carrier.length long roof small
  rw [size] at saving numerical
  exact C32DetachedRowCharge.impossible G minimum margin P Q apart standard row tags tagsInj shared
    T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms exclude
end Erdos556External.C20Q3FanExecute
