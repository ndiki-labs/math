module
import all C18FourDataBook
import all Odd33TaggedAccounting
import all Odd35LocalRoute
import all CroppedUnorderedGapBudget
import all Odd35LowPhysical
import all Odd34FourDetour
import all C18PairBound
import all Odd35LowWitness
import all C18RecruitBook

namespace Erdos556External.C18FourDetached
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem impossible {V : Type u} [Fintype V] {p q δ surplus t n : Nat} (G : SimpleGraph V)
    (minimum : ∀ x, δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (rows : Fin 5→Outside P)
    (tag : Fin t→Exterior P Q apart) (once : Function.Injective tag)
    (separate : ∀ i j : Fin 5,i≠j→∀ z : Exterior P Q apart,(∀ a,z≠tag a)→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False)
    (T : Path G.Adj (n+1)) (disjoint : ∀ i j,P.vertex i≠T.vertex j)
    (placement : Fin 4→Fin (n+1)) (injective : Function.Injective placement)
    (onCarrier : ∀ i,T.vertex (placement i)=(rows (i.castAdd 1)).val)
    {weight : Nat}
    (onTags : (∑ i,contacts Q (rows i).val)+
      (∑ a : Fin t,Fintype.card {i : Fin 5 // G.Adj (rows i).val (tag a).val.val})≤weight)
    (detached : contacts P (rows 4).val≤7)
    (strict : n+1+7+weight < δ+surplus+q+2+t+(p+n+1)/5) : False := by
  classical
  have onP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard placement injective
  simp only [onCarrier] at onP
  have totalContacts : (∑ i : Fin 5,contacts P (rows i).val)=
      (∑ i : Fin 4,contacts P (rows (i.castAdd 1)).val)+contacts P (rows 4).val := by
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
    have five : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide +kernel
    rw [four,five]
    rw [Finset.sum_insert (by decide : (0 : Fin 4)∉({1,2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4)∉({2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4)∉({3} : Finset (Fin 4))),Finset.sum_singleton]
    rw [Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    change contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+
      (contacts P (rows 3).val+contacts P (rows 4).val)))=
      contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+contacts P (rows 3).val))+
        contacts P (rows 4).val
    omega
  have order := split_order G P Q apart
  have charged := Odd33TaggedAccounting.charge G minimum P Q apart rows tag once separate
  rw [totalContacts] at charged
  omega

#print axioms impossible
end Erdos556External.C18FourDetached


namespace Erdos556External.C18FourSparseTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowPhysical Odd35LocalRoute C18FourSparseData
open Odd35LowData (sameEdge)
open Odd34FourFanData (Model graph)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 17≤δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (lowB : contacts P b.val.val≤7) (lowC : contacts P c.val.val≤7)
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
  rcases numerical with ⟨chosen,detached⟩|⟨lastIn,full⟩
  · have low : contacts P (row 4).val≤7 := by
      change contacts P (label (R.atRow 4))≤7
      rcases chosen with eq|eq
      · rw [eq]; exact lowB
      rw [eq]; exact lowC
    rw [size] at detached
    exact C18FourDetached.impossible G minimum margin P Q apart standard row tags tagsInj shared
      T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) low (by omega)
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
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjointT standard embed allOnce
  simp only [atEmbed] at payP
  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  rw [size] at full
  omega

#print axioms exclude
end Erdos556External.C18FourSparseTransport


namespace Erdos556External.C18FourEndsNeighbors
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem at_core {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 12≤δ) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Fin 5)
    (low : contacts P (Q.vertex i)≤7)
    (offB : ¬G.Adj (Q.vertex i) b.val.val) (offC : ¬G.Adj (Q.vertex i) c.val.val) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  change contacts P x.val≤7 at low
  have qCap : contacts Q x.val≤4 :=
    contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have noN : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases bEq : z=b
    · exact offB (bEq ▸ hit)
    by_cases cEq : z=c
    · exact offC (cEq ▸ hit)
    exact missing z bEq cEq hit
  rw [noN,Finset.card_empty] at lower
  omega

#print axioms at_core
theorem at_witness {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 12≤δ) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (outsideQ : Exterior P Q apart) (qCap : contacts Q outsideQ.val.val≤2)
    (low : contacts P outsideQ.val.val≤7)
    (excluded : Finset (Exterior P Q apart)) (small : excluded.card≤2) :
    ∃ z : Exterior P Q apart,z∉excluded ∧ G.Adj outsideQ.val.val z.val.val := by
  classical
  let x := outsideQ.val
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  change contacts P x.val≤7 at low
  change contacts Q x.val≤2 at qCap
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have sub : N⊆excluded := by
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    exact Classical.byContradiction fun different=>missing z different hit
  have nCap := (Finset.card_le_card sub).trans small
  omega

#print axioms at_witness
end Erdos556External.C18FourEndsNeighbors


namespace Erdos556External.C18FourEndsTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowPhysical Odd35LocalRoute C18FourEndsData
open Odd35LowData (sameEdge)
open Odd34FourFanData (Model graph)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def extras {Z : Type u} (b c z u : Z) (i : Fin 4) : Z :=
  if i=0 then b else if i=1 then c else if i=2 then z else u

private theorem extras_inj {Z : Type u} (b c z u : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c)
    (ub : u≠b) (uc : u≠c) (uz : u≠z) : Function.Injective (extras b c z u) := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> simp_all [extras]
 
theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (floor : 1≤surplus) (credit : 17≤δ+surplus) (stock : 12≤δ) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (lowOne : contacts P (Q.vertex 1)≤7) (lowB : contacts P b.val.val≤7)
    (offB : ¬G.Adj (Q.vertex 1) b.val.val) (offC : ¬G.Adj (Q.vertex 1) c.val.val)
    (qCap : contacts Q b.val.val≤2)
    (M : Model) (physical : ∀ i j : Fin 7,graph M i j=true ↔ G.Adj (labels b c i) (labels b c j))
    (result : (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R)) : False := by
  classical
  obtain ⟨z,zb,zc,anchor⟩ := C18FourEndsNeighbors.at_core G minimum stock roof P Q apart standard b c 1 lowOne offB offC
  let excluded : Finset (Exterior P Q apart) := {c,z}
  have few : excluded.card≤2 := by
    have bound := Finset.card_insert_le c ({z} : Finset (Exterior P Q apart))
    rw [Finset.card_singleton] at bound
    exact bound
  obtain ⟨u,fresh,secondAnchor⟩ := C18FourEndsNeighbors.at_witness G minimum stock roof P Q apart
    standard b qCap lowB excluded few
  have ub : u≠b := by
    intro eq
    subst u
    exact G.irrefl secondAnchor
  have apartTags : u≠b ∧ u≠c ∧ u≠z := ⟨ub,by simpa [excluded] using fresh⟩
  let tags := extras b c z u
  have tagsInj := extras_inj b c z u different zb zc apartTags.1 apartTags.2.1 apartTags.2.2
  let label : Fin 9→V := Fin.append Q.vertex (fun k : Fin 4=>(tags k).val.val)
  have coreLabel (i : Fin 5) : label (Fin.castAdd 4 i)=Q.vertex i := by
    simp [label]
  have extraLabel (i : Fin 4) : label (Fin.natAdd 5 i)=(tags i).val.val := by
    simp [label]
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
      · intro d eq
        rw [coreLabel,coreLabel] at eq
        exact congrArg (Fin.castAdd 4) (Q.injective eq)
      intro d eq
      rw [coreLabel,extraLabel] at eq
      exact ((tags d).property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d eq
      rw [extraLabel,coreLabel] at eq
      exact ((tags a).property d (Subtype.ext eq.symm)).elim
    intro d eq
    rw [extraLabel,extraLabel] at eq
    exact congrArg (Fin.natAdd 5) (tagsInj (Subtype.ext (Subtype.ext eq)))
  have avoided (i : Fin (p+1)) (j : Fin 9) : P.vertex i≠label j := by
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d
      rw [coreLabel]
      exact apart i d
    intro d
    rw [extraLabel]
    exact (tags d).val.property i
  have first : label 0=Q.vertex 0 := coreLabel 0
  have last : label 4=Q.vertex 4 := coreLabel 4
  have embed (i : Fin 7) : label (Fin.castAdd 2 i)=labels b c i := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ i
    · intro d
      have eq : Fin.castAdd 2 (Fin.castAdd 2 d)=Fin.castAdd 4 d := Fin.ext rfl
      rw [eq,coreLabel,labels,Fin.append_left]
    intro d
    fin_cases d <;> rfl
  have restrictBase (i : Fin 9) (h : i.val<7) : label i=labels b c ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 2 (⟨i.val,h⟩ : Fin 7)=i := Fin.ext rfl
    simpa only [eq] using embed ⟨i.val,h⟩
  have baseEdge (i j : Fin 9) (h : i.val<7 ∧ j.val<7) :
      graph M ⟨i.val,h.1⟩ ⟨j.val,h.2⟩=true ↔ G.Adj (label i) (label j) := by
    rw [restrictBase i h.1,restrictBase j h.2]
    exact physical _ _
  have knownSound (i j : Fin 9) (hit : known M i j=true) : G.Adj (label i) (label j) := by
    unfold known at hit
    split at hit
    · rename_i h
      exact (baseEdge i j h).mp hit
    rcases Bool.or_eq_true_iff.mp hit with first|second
    · rcases of_decide_eq_true first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact anchor
      exact anchor.symm
    rcases of_decide_eq_true second with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact secondAnchor
    exact secondAnchor.symm
  have upperSound (i j : Fin 9) (hit : G.Adj (label i) (label j)) : upper M i j=true := by
    unfold upper
    split
    · rename_i h
      exact (baseEdge i j h).mpr hit
    exact decide_eq_true (fun same=>G.irrefl (same ▸ hit))
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 4
      first last route (fun i j=>known M i j=true) certified knownSound)
  let W := R.payload
  obtain ⟨rowNodup,subset,walk,shares,absent⟩ := verified
  obtain ⟨support,numerical⟩ := fit
  have knownEdges (i j : Fin 9) (hit : allowed R i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := knownSound edge.1 edge.2 (List.all_eq_true.mp support edge listed)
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
  have blocked (i j : Fin 9) (hit : G.Adj (label i) (label j)) : counted M R i j=true := by
    unfold counted
    rw [upperSound i j hit, Bool.true_and]
    cases h : R.payload.absent.any (fun r=>sameEdge i j r.1.1 r.1.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨r,mem,pair⟩ := List.any_eq_true.mp h
      have extra := of_decide_eq_true pair
      have valid := of_decide_eq_true (List.all_eq_true.mp absent r mem)
      apply detour
      apply Odd35LocalRoute.extend G P Q label once avoided 0 4 first last r.2 _ valid
      intro x y edge
      rcases edge with edge|edge
      · exact knownEdges x y edge
      rcases of_decide_eq_true edge with ⟨a,d⟩|⟨a,d⟩ <;>
        rcases extra with ⟨iEq,jEq⟩|⟨iEq,jEq⟩
      · simpa [a,d,iEq,jEq] using hit
      · simpa [a,d,iEq,jEq] using hit.symm
      · simpa [a,d,iEq,jEq] using hit.symm
      · simpa [a,d,iEq,jEq] using hit
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 9)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 9) : label x≠w.val.val := by
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ x
      · intro a
        rw [coreLabel]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      rw [extraLabel]
      intro eq
      exact awayTags a (Subtype.ext (Subtype.ext eq.symm))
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
    have safe (a : Fin (p+1)) (x : Option (Fin 9)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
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
  have carrierAtLeast : k≤n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective embedding injective
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjointT standard embedding injective
  simp only [positions] at payP
  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 5 // counted M R (W.atRow i) (Fin.castAdd 4 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // counted M R (W.atRow i) (Fin.castAdd 4 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,coreLabel] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 4) :
      Fintype.card {i : Fin k // G.Adj (row i).val (tags j).val.val}≤costExtra M R j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin k // counted M R (W.atRow i) (Fin.natAdd 5 j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,extraLabel] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun j _=>countExt j)
  rcases numerical with ⟨length,carrierBound⟩|⟨length,carrierBound⟩
  · have len : k=5 := length
    have full := congrArg (fun a : Nat=>a*δ) len
    change W.carrier.length+costQ M R+(∑ j : Fin 4,costExtra M R j)<27+(12+W.carrier.length)/6 at carrierBound
    have gap : (12+W.carrier.length)/6≤(p+n+1)/(k+1) := by rw [len,size];omega
    omega
  · have len : k=4 := length
    have full := congrArg (fun a : Nat=>a*δ) len
    change W.carrier.length+costQ M R+(∑ j : Fin 4,costExtra M R j)<11+(12+W.carrier.length)/5 at carrierBound
    have gap : (12+W.carrier.length)/5≤(p+n+1)/(k+1) := by rw [len,size];omega
    omega

#print axioms exclude
end Erdos556External.C18FourEndsTransport


namespace Erdos556External.C18FourCases
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowData Odd35LowPattern Odd35LowPhysical Odd34FourFanData Odd35LowWitness
open scoped Classical
set_option autoImplicit false
universe u

private theorem profiles_exhaust (i j : Fin 5) (far : i.val+1 < j.val)
    (extra : Option (Fin 5)) (permitted : noCollision i j extra=true) :
    ∃ code : Fin 7,∀ k : Fin 5,back extra i j k=true ↔ k∈profile code := by
  have audit : ∀ (i j : Fin 5), i.val+1 < j.val → ∀ extra : Option (Fin 5),
      noCollision i j extra=true → ∃ code : Fin 7,∀ k : Fin 5,back extra i j k=true ↔ k∈profile code := by
    decide +kernel
  exact audit i j far extra permitted

private theorem stepAt {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j : Fin 5) (successor : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
  let t : Fin 4 := ⟨i.val,by have := j.isLt;omega⟩
  have one : t.castSucc=i := Fin.ext rfl
  have two : t.succ=j := Fin.ext successor
  have step : G.Adj (Q.vertex t.castSucc) (Q.vertex t.succ) := Q.step t
  rwa [one,two] at step

private theorem core_agrees {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (M : Model) (same : ∀ e : Fin 6, e∈M.chords ↔ G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2))
    (x y : Fin 5) : core M x y=true ↔ G.Adj (Q.vertex x) (Q.vertex y) := by
  unfold core
  simp only [decide_eq_true_eq]
  constructor
  · rintro (next|before|⟨e,member,eq⟩)
    · exact stepAt G Q x y next
    · exact (stepAt G Q y x before).symm
    have hit := (same e).mp member
    rw [eq] at hit
    by_cases order : x<y
    · exact by simpa [normalized,order] using hit
    exact (by simpa [normalized,order] using hit.symm)
  intro edge
  by_cases next : x.val+1=y.val
  · exact .inl next
  by_cases previous : y.val+1=x.val
  · exact .inr (.inl previous)
  have different : x≠y := fun eq=>G.irrefl (eq ▸ edge)
  have audit : ∀ x y : Fin 5,x≠y → x.val+1≠y.val → y.val+1≠x.val →
      ∃ e : Fin 6,chord e=normalized x y := by decide +kernel
  obtain ⟨d,eq⟩ := audit x y different next previous
  refine .inr (.inr ⟨d,(same d).mpr ?_,eq⟩)
  rw [eq]
  by_cases order : x<y
  · simpa [normalized,order] using edge
  simpa [normalized,order] using edge.symm

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (floor : 1≤surplus) (stock : 12≤δ) (credit : 17≤δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (start finish : Fin (p+1)) (gap : start.val+8=finish.val)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (b c : Exterior P Q apart) (different : b≠c) (i j : Fin 5) (separated : i.val+1 < j.val)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val) :
    False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have cap (w : Exterior P Q apart) : contacts Q w.val.val≤3 := by
    have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift w.val w.property
    change 2*contacts Q w.val.val≤6 at bound
    omega
  have differentEnds : i≠j := fun eq=>by rw [eq] at separated;omega
  obtain ⟨optB,passB,_,linksB⟩ := exact_contacts G P Q apart detour b i j differentEnds bi bj (cap b)
  obtain ⟨optC,passC,_,linksC⟩ := exact_contacts G P Q apart detour c i j differentEnds ci cj (cap c)
  obtain ⟨B,tagB⟩ := profiles_exhaust i j separated optB passB
  obtain ⟨C,tagC⟩ := profiles_exhaust i j separated optC passC
  let chords := (Finset.univ : Finset (Fin 6)).filter (fun e=>G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2))
  let M : Model := ⟨chords,B,C,decide (G.Adj b.val.val c.val.val)⟩
  have toB (k : Fin 5) : k∈profile B ↔ G.Adj (Q.vertex k) b.val.val := (tagB k).symm.trans (linksB k)
  have toC (k : Fin 5) : k∈profile C ↔ G.Adj (Q.vertex k) c.val.val := (tagC k).symm.trans (linksC k)
  have toQ (e : Fin 6) : e∈M.chords ↔ G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2) := by
    change e∈chords ↔ _
    simp [chords]
  have shape : Odd34FourFanData.Shape M := by
    unfold Odd34FourFanData.Shape
    change 2≤(profile B∩profile C).card
    have placed : ({i,j} : Finset (Fin 5))⊆profile B∩profile C := by
      intro k mem
      rcases Finset.mem_insert.mp mem with same|last
      · rw [same]
        exact Finset.mem_inter.mpr ⟨(toB i).mpr bi,(toC i).mpr ci⟩
      rw [Finset.mem_singleton.mp last]
      exact Finset.mem_inter.mpr ⟨(toB j).mpr bj,(toC j).mpr cj⟩
    have count := Finset.card_le_card placed
    simpa [differentEnds] using count
  have localCore (k : Fin 5) : labels b c (Fin.castAdd 2 k)=Q.vertex k := by
    rw [labels,Fin.append_left]
  have tagFive : labels b c 5=b.val.val := by
    change labels b c (Fin.natAdd 5 (0:Fin 2))=b.val.val
    rw [labels,Fin.append_right]
    rfl
  have tagSix : labels b c 6=c.val.val := by
    change labels b c (Fin.natAdd 5 (1:Fin 2))=c.val.val
    rw [labels,Fin.append_right]
    rfl
  have actual (x y : Fin 7) : graph M x y=true ↔ G.Adj (labels b c x) (labels b c y) := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ x
    · intro a
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ y
      · intro d
        have co (a : Fin 5) : coreOf (q:=4) (Fin.castAdd 2 a)=some a := by
          unfold coreOf
          have small : (Fin.castAdd 2 a).val<5 := a.isLt
          rw [dite_eq_left small]
          rfl
        simp only [graph,co,labels,Fin.append_left]
        exact core_agrees G Q M toQ a d
      intro d
      have options : d=0 ∨ d=1 := by omega
      rcases options with rfl|rfl
      · simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,a.isLt] using toB a
      simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,a.isLt] using toC a
    intro a
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ y
    · intro d
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,d.isLt] using (toB d).trans ⟨fun e=>e.symm,fun e=>e.symm⟩
      simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,d.isLt] using (toC d).trans ⟨fun e=>e.symm,fun e=>e.symm⟩
    intro d
    have options (x : Fin 2) : x=0 ∨ x=1 := by omega
    rcases options a with rfl|rfl <;> rcases options d with rfl|rfl <;>
      simp [graph,coreOf,M,tagFive,tagSix,adj_comm]
  have lowB : contacts P b.val.val≤7 := C18PairBound.bounded G P Q apart standard roof
    start finish gap enter leave b i bi true
  have lowC : contacts P c.val.val≤7 := C18PairBound.bounded G P Q apart standard roof
    start finish gap enter leave c i ci true
  have lowOne : contacts P (Q.vertex 1)≤7 := C18PairBound.bounded G P Q apart standard roof
    start finish gap enter leave b i bi false
  by_cases ends : M.b=2 ∧ M.c=2
  · have optionB : B=2 := ends.1
    have optionC : C=2 := ends.2
    have endpoints (k : Fin 5) : k∈profile (2 : Fin 7) ↔ k=0 ∨ k=4 := by
      revert k
      decide +kernel
    have onlyB (k : Fin 5) : G.Adj (Q.vertex k) b.val.val ↔ k=0 ∨ k=4 := by
      rw [←toB,optionB]
      exact endpoints k
    have onlyC (k : Fin 5) : G.Adj (Q.vertex k) c.val.val ↔ k=0 ∨ k=4 := by
      rw [←toC,optionC]
      exact endpoints k
    have offB : ¬G.Adj (Q.vertex 1) b.val.val := fun e=>(by decide : ¬((1 : Fin 5)=0 ∨ (1 : Fin 5)=4)) ((onlyB 1).1 e)
    have offC : ¬G.Adj (Q.vertex 1) c.val.val := fun e=>(by decide : ¬((1 : Fin 5)=0 ∨ (1 : Fin 5)=4)) ((onlyC 1).1 e)
    have qCap : contacts Q b.val.val≤2 := by
      change Fintype.card {k : Fin 5 // G.Adj b.val.val (Q.vertex k)}≤2
      rw [Fintype.card_subtype]
      have eq : (Finset.univ.filter fun k : Fin 5=>G.Adj b.val.val (Q.vertex k))={0,4} := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
        exact (G.adj_comm _ _).trans (onlyB k)
      rw [eq]
      decide +kernel
    exact C18FourEndsTransport.exclude G minimum margin floor credit stock long roof P Q apart standard detour
      b c different lowOne lowB offB offC qCap M actual (C18FourEndsData.choose M shape ends)
  exact C18FourSparseTransport.exclude G minimum margin credit long (by omega) P Q apart standard detour
    b c different lowB lowC M actual (C18FourSparseData.choose M shape ends)

#print axioms exclude
end Erdos556External.C18FourCases


namespace Erdos556External.C18FourDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 1≤surplus) (stock : 12≤δ) (credit : 17≤δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (start finish : Fin (p+1)) (gap : start.val+8=finish.val)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish)) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,apartRows,b,c,shared⟩ := C18FourRecruit.recruit G minimum margin credit long roof P Q apart start finish gap enter leave standard detour
  exact C18FourCases.exclude G minimum margin floor stock credit long roof P Q apart standard detour start finish gap enter leave b c
    shared.1 i j apartRows shared.2.1 shared.2.2.1 shared.2.2.2.1 shared.2.2.2.2

#print axioms extend
end Erdos556External.C18FourDetour
