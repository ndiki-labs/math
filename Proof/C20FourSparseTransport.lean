module
import all C32DetachedRowCharge
import all C22FourSparseData
import all Odd35LowPhysical

namespace Erdos556External.C20FourSparseTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowPhysical Odd35LocalRoute C22FourSparseData
open Odd35LowData (sameEdge)
open Odd34FourFanData (Model graph)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem shift_at_fourteen (p length : Nat) (lo : 14≤p) (hi : p≤17) (small : length≤7) :
    length+(p+2)/2≤shift length+(p+length)/5 := by
  have audit : ∀ (p : Fin 18) (l : Fin 8), 14≤p.val →
      l.val+(p.val+2)/2≤shift l.val+(p.val+l.val)/5 := by decide +kernel
  exact audit ⟨p,by omega⟩ ⟨length,by omega⟩ lo

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 20≤δ+surplus) (long : 14≤p) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (M : Model) (physical : ∀ i j : Fin 7,graph M i j=true ↔ G.Adj (labels b c i) (labels b c j))
    (result : (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R)) : False := by
  classical
  let label := labels b c
  have once := labels_inj b c different
  have avoided := away b c
  have first : label 0=Q.vertex 0 := by exact label_first b c
  have last : label 4=Q.vertex 4 := by exact label_last b c
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 4
      first last route (fun i j=>graph M i j=true) certified (fun i j=>(physical i j).mp))
  obtain ⟨rowLength,rowNodup,subset,walk,shares⟩ := verified
  obtain ⟨support,small,numerical⟩ := fit
  have knownEdges (i j : Fin 7) (hit : R.allowed i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := (physical _ _).mp (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let tags := extras b c
  have tagsInj := extras_inj b c different
  let row (i : Fin 5) : Outside P := ⟨label (R.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective R.atRow :=
    Odd35LocalRoute.injective 0 R.rows rowLength rowNodup
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 7) : label x≠w.val.val := by
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ x
      · intro a
        simp only [label,labels,Fin.append_left]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      simp only [label,labels,Fin.append_right]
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
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some 4) first last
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
      Fintype.card {j : Fin 5 // graph M (R.atRow i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // graph M (R.atRow i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,(physical _ _).mpr (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤costTag M R j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 5 j)=true} :=
      ⟨i.val,(physical _ _).mpr (by simpa only [row,tags,label,labels,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 2))) (fun j _=>countExt j)
  rcases numerical with detached|⟨lastIn,full⟩
  · have saving := shift_at_fourteen p R.carrier.length long roof small
    rw [size] at saving detached
    exact C32DetachedRowCharge.impossible G minimum margin P Q apart standard row tags tagsInj shared
      T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)
  have every (i : Fin 5) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    refine Fin.addCases (m:=4) (n:=1) ?_ ?_ i
    · intro t
      exact atAny _ (inside t)
    intro t
    have zero : t=(0 : Fin 1) := Subsingleton.elim _ _
    subst t
    have atLast : Fin.natAdd 4 (0 : Fin 1)=(4 : Fin 5) := rfl
    rw [atLast]
    exact atAny 4 (List.contains_iff_mem.mp lastIn)
  choose embed atEmbed using every
  have allOnce : Function.Injective embed := by
    intro i j equal
    exact rowIdentity (once ((atEmbed i).symm.trans ((congrArg T.vertex equal).trans (atEmbed j))))
  have payP := Odd35LocalAccounting.pathBudget G P T disjointT standard embed allOnce
  simp only [atEmbed] at payP
  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  rw [size] at full
  omega

#print axioms exclude
end Erdos556External.C20FourSparseTransport
