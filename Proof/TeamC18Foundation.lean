module
public meta import Lean.PrivateName
import all Erdos556External.DiracActualCycle
import all Erdos556External.HamiltonConnectedClosure
import all C32SpliceFans
import all C40SpliceRanking
import all C40RankedShoreEdges
import all Erdos556External.Even47GraphCaps
import all EvenSeparatorPaidCut
import all C46ClosureNumbers
import all C46TruncatedShore
import all EvenSeparatorDeficit
import all Erdos556External.CutEdgeBudget
import all Erdos556External.EvenPaidSeparator
import all Erdos556External.FiniteBooleanRows
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.BipartiteJacksonCovering
import all Erdos556External.BipartiteBalancedGRSFinal

namespace Erdos556External.C18PartialCycleClosure
open SimpleGraph Erdos556.OddWindows PathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u

macro "diracCycleFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DiracActualCycle
    `Erdos556External.DiracActualCycle.closed_order))

private theorem endpoint_chords {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (onto : Function.Surjective P.vertex)
    (dense : p+1≤TwoPathExtension.degree G.Adj (P.vertex ⟨0,by omega⟩)+
      TwoPathExtension.degree G.Adj (P.vertex ⟨p,by omega⟩)) :
    ∃ i : Fin p, G.Adj (P.vertex ⟨p,by omega⟩) (P.vertex i.castSucc) ∧
      G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex i.succ) := by
  classical
  let x := P.vertex ⟨0,by omega⟩
  let y := P.vertex ⟨p,by omega⟩
  let A := {i : Fin p // G.Adj y (P.vertex i.castSucc)}
  let B := {i : Fin p // G.Adj x (P.vertex i.succ)}
  let f : A → {v // G.Adj y v} := fun i => ⟨P.vertex i.val.castSucc,i.property⟩
  let g : B → {v // G.Adj x v} := fun i => ⟨P.vertex i.val.succ,i.property⟩
  have fOne : Function.Injective f := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have values := congrArg (fun i : Fin (p+1) => i.val) indices
    exact Subtype.ext (Fin.ext values)
  have gOne : Function.Injective g := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have value := congrArg Fin.val indices
    exact Subtype.ext (Fin.ext (by change a.val.val+1=b.val.val+1 at value;omega))
  have fOnto : Function.Surjective f := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have before : i.val<p := by
      by_contra no
      have same : i=(⟨p,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=p;have := i.isLt;omega)
      have endpoint : y=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj y v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val,before⟩
    have same : j.castSucc=i := Fin.ext rfl
    have endpoint : P.vertex j.castSucc=v.val := (congrArg P.vertex same).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have gOnto : Function.Surjective g := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have after : Nat.succ 0 ≤ i.val := by
      by_contra no
      have same : i=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=0;omega)
      have endpoint : x=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj x v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val-1,by have := i.isLt;omega⟩
    have next : j.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
    have endpoint : P.vertex j.succ=v.val := (congrArg P.vertex next).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have first : Fintype.card A=TwoPathExtension.degree G.Adj y :=
    Fintype.card_congr (Equiv.ofBijective f ⟨fOne,fOnto⟩)
  have last : Fintype.card B=TwoPathExtension.degree G.Adj x :=
    Fintype.card_congr (Equiv.ofBijective g ⟨gOne,gOnto⟩)
  by_contra absent
  let sum : A⊕B → Fin p := Sum.elim Subtype.val Subtype.val
  have once : Function.Injective sum := by
    rintro (a|b) (a'|b') same
    · exact congrArg Sum.inl (Subtype.ext same)
    · change a.val=b'.val at same
      exact False.elim (absent ⟨a.val,a.property,same.symm ▸ b'.property⟩)
    · change b.val=a'.val at same
      exact False.elim (absent ⟨a'.val,a'.property,same ▸ b.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective sum once
  rw [Fintype.card_sum,Fintype.card_fin,first,last] at count
  change p+1≤TwoPathExtension.degree G.Adj x+TwoPathExtension.degree G.Adj y at dense
  omega

def CycleOrder {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ rim : Fin 18 → V, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (i+1))

private theorem pull {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=18) {u v : V} (distinct : u≠v)
    (density : 18≤G.degree u+G.degree v)
    (cycle : CycleOrder ((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G distinct)) :
    CycleOrder G := by
  classical
  obtain ⟨rim,once,edge⟩ := cycle
  by_cases ready : ∀ i : Fin 18,G.Adj (rim i) (rim (i+1))
  · exact ⟨rim,once,ready⟩
  push Not at ready
  obtain ⟨gap,missing⟩ := ready
  have endpoints (i : Fin 18) (absent : ¬G.Adj (rim i) (rim (i+1))) :
      (rim i=u ∧ rim (i+1)=v) ∨ (rim i=v ∧ rim (i+1)=u) := by
    have enlarged := edge i
    change G.Adj (rim i) (rim (i+1)) ∨ _ at enlarged
    exact enlarged.resolve_left absent
  have noDouble (i : Fin 18) : i+1+1≠i := by
    intro same
    have value := congrArg Fin.val same
    simp only [Fin.val_add] at value
    have below := i.isLt
    change ((i.val+1)%18+1)%18=i.val at value
    omega
  have unique (i : Fin 18) (absent : ¬G.Adj (rim i) (rim (i+1))) : i=gap := by
    rcases endpoints i absent with ⟨start,finish⟩|⟨start,finish⟩ <;>
      rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩
    · exact once (start.trans x.symm)
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    exact once (start.trans x.symm)
  let rotation (j : Fin 18) := (gap+1)+j
  have rotationOnce : Function.Injective rotation := by
    intro x y same
    exact add_left_cancel same
  have goesBack : rotation 17=gap := by
    dsimp [rotation]
    rw [add_assoc,show (1:Fin 18)+17=0 by decide,add_zero]
  let P : Path G.Adj (17+1) := {
    vertex := rim ∘ rotation
    injective := once.comp rotationOnce
    step := by
      intro i
      have step : rotation i.succ=rotation i.castSucc+1 := by
        rw [show i.succ=(i.castSucc : Fin 18)+1 by
          apply Fin.ext
          rw [Fin.val_add]
          exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm]
        exact (add_assoc _ _ _).symm
      change G.Adj (rim (rotation i.castSucc)) (rim (rotation i.succ))
      rw [step]
      by_contra no
      have same := rotationOnce ((unique _ no).trans goesBack.symm)
      have value := congrArg Fin.val same
      change i.val=17 at value
      have below := i.isLt
      omega }
  have onto : Function.Surjective P.vertex := by
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.injective,by simp [size]⟩).2
  have sum : 18≤TwoPathExtension.degree G.Adj (P.vertex 0)+
      TwoPathExtension.degree G.Adj (P.vertex 17) := by
    have partition (x : V) : TwoPathExtension.degree G.Adj x=G.degree x :=
      (G.card_neighborSet_eq_degree x)
    rw [partition,partition]
    change 18≤G.degree (rim (rotation 0))+G.degree (rim (rotation 17))
    rw [goesBack,show rotation 0=gap+1 by simp [rotation]]
    rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
  obtain ⟨j,near,far⟩ := endpoint_chords P onto sum
  obtain ⟨Q,closes⟩ := diracCycleFact% P j near far
  refine ⟨Q.vertex,Q.injective,?_⟩
  intro i
  by_cases last : i.val=17
  · have equal : i=17 := Fin.ext last
    subst i
    exact closes
  let k : Fin 17 := ⟨i.val,by have := i.isLt;omega⟩
  have left : k.castSucc=i := Fin.ext rfl
  have right : k.succ=i+1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm
  have link : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
  rwa [left,right] at link

theorem close {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=18)
    (progress : ∀ H : SimpleGraph V,G≤H → CycleOrder H ∨
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ 18≤H.degree u+H.degree v) : CycleOrder G := by
  classical
  let capacity := (⊤ : SimpleGraph V).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph V,G≤H → capacity-H.edgeFinset.card=k → CycleOrder H := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      rcases progress H covered with ready|⟨u,v,distinct,missing,sum⟩
      · exact ready
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H distinct
      have sub : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge sub (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      exact pull H size distinct sum (ih _ smaller J (covered.trans sub) rfl)
  exact descend _ G le_rfl rfl

#print axioms close
end Erdos556External.C18PartialCycleClosure

namespace Erdos556External.C18SplicedCycle
open SimpleGraph C32SpliceFans
set_option autoImplicit false
universe u

def Shape (q r k : Nat) : Prop :=
  (q=7 ∧ r=9 ∧ k=2) ∨ (q=8 ∧ r=9 ∧ k=1) ∨ (q=9 ∧ r=8 ∧ k=1)

instance (q r k : Nat) : Decidable (Shape q r k) := by unfold Shape; infer_instance

theorem total {q r k : Nat} (shape : Shape q r k) : q+r+k=18 := by
  rcases shape with h|h|h <;> omega

theorem insert_count {q r k : Nat} (shape : Shape q r k) : k=1 ∨ k=2 := by
  rcases shape with h|h|h <;> omega

private def path (q r k : Nat) (shared : Bool) : List Nat :=
  let joins := if shared then [[q,q+r,q+1,q+r+1,q+2]]
    else (List.range k).map (fun i=>[q+2*i,q+r+i,q+2*i+1])
  let used := if shared then 3 else 2*k
  let single := (List.range (r-used)).map (fun i=>[q+used+i])
  let blocks := joins++single
  (blocks.zipIdx.flatMap fun (block,i)=>i::block) ++
    ((List.range (q-blocks.length)).map fun i=>blocks.length+i)

private def rim (q r k : Nat) (shared : Bool) (i : Fin 18) : Fin 18 :=
  ⟨((path q r k shared)[i.val]?.getD 0)%18, Nat.mod_lt _ (by decide)⟩

private def attachment (q r k : Nat) (shared : Bool) (i j : Fin 18) : Prop :=
  ∃ z : Fin k, i.val=q+r+z.val ∧ (j.val=q+slot shared z.val ∨ j.val=q+slot shared z.val+1)

private instance (q r k : Nat) (shared : Bool) (i j : Fin 18) : Decidable (attachment q r k shared i j) := by
  unfold attachment
  infer_instance

private def Allowed (q r k : Nat) (shared : Bool) (i j : Fin 18) : Prop :=
  (i.val<q ∧ j.val<q ∧ i≠j) ∨ (i.val<q ∧ q ≤ j.val ∧ j.val<q+r) ∨
    (j.val<q ∧ q ≤ i.val ∧ i.val<q+r) ∨ attachment q r k shared i j ∨ attachment q r k shared j i

private instance (q r k : Nat) (shared : Bool) (i j : Fin 18) : Decidable (Allowed q r k shared i j) := by
  unfold Allowed
  infer_instance

private def Verified (q r k : Nat) (shared : Bool) : Prop :=
  (∀ i j : Fin 18,rim q r k shared i=rim q r k shared j → i=j) ∧
    (∀ i : Fin 18, Allowed q r k shared (rim q r k shared i) (rim q r k shared (i+1)))

private instance (q r k : Nat) (shared : Bool) : Decidable (Verified q r k shared) := by
  unfold Verified
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified {q r k : Nat} {shared : Bool} (shape : Shape q r k)
    (sharedOnly : shared=true → k=2) : Verified q r k shared := by
  rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    cases shared <;> first | exact (by have := sharedOnly rfl;omega) | decide +kernel

theorem cycle {V : Type u} {shared : Bool} (G : SimpleGraph V) (A S B : List V)
    (shape : Shape A.length S.length B.length) (once : (A++S++B).Nodup)
    (inside : ∀ a∈A,∀ b∈A,a≠b → G.Adj a b)
    (cross : ∀ a∈A,∀ b∈S,G.Adj a b)
    (room : 2*B.length ≤ S.length)
    (sharedOnly : shared=true → B.length=2)
    (fans : ∀ b : Fin B.length,
      G.Adj B[b.val] (S[slot shared b.val]'(by have h:=b.isLt;cases shared <;> simp [slot] <;> omega)) ∧
      G.Adj B[b.val] (S[slot shared b.val+1]'(by have h:=b.isLt;cases shared <;> simp [slot] <;> omega))) : C18PartialCycleClosure.CycleOrder G := by
  let q := A.length
  let r := S.length
  let k := B.length
  have count : q+r+k=18 := total shape
  let L := A++S++B
  have mass : L.length=18 := by simpa only [L,List.length_append] using total shape
  let point (i : Fin 18) := L[i.val]'(by rw [mass]; exact i.isLt)
  have point_inj : Function.Injective point := by
    intro i j same
    exact Fin.ext (once.eq_of_getElem_eq (by rw [mass]; exact i.isLt) (by rw [mass]; exact j.isLt) same)
  have pointA (i : Fin 18) (left : i.val<q) : point i=A[i.val] := by
    dsimp [point,L]
    rw [List.getElem_append_left (by rw [List.length_append]; omega),List.getElem_append_left left]
  have pointS (i : Fin 18) (left : q ≤ i.val) (right : i.val<q+r) :
      point i=S[i.val-q]'(by omega) := by
    dsimp [point,L]
    rw [List.getElem_append_left (by rw [List.length_append]; exact right),List.getElem_append_right left]
  have pointB (i : Fin 18) (left : q+r ≤ i.val) : point i=B[i.val-(q+r)]'(by have hi := i.isLt; omega) := by
    dsimp [point,L]
    rw [List.getElem_append_right (by rw [List.length_append]; exact left)]
    simp only [List.length_append,q,r]
  obtain ⟨onceRim,edge⟩ := verified shape sharedOnly
  refine ⟨point ∘ rim q r k shared,point_inj.comp onceRim,?_⟩
  have actual (i j : Fin 18) (link : Allowed q r k shared i j) : G.Adj (point i) (point j) := by
    have joined (i j : Fin 18) (link : attachment q r k shared i j) : G.Adj (point i) (point j) := by
      obtain ⟨z,zi,zj⟩ := link
      have range := z.isLt
      have slotFit : slot shared z.val+1<r := by
        change z.val<B.length at range
        change slot shared z.val+1<S.length
        cases shared <;> simp [slot] <;> omega
      have atB : point i=B[z.val] := by
        rw [pointB i (by omega)]
        congr 1
        omega
      rw [atB]
      rcases zj with first|second
      · have atS : point j=S[slot shared z.val]'(by cases shared <;> simp [slot] <;> omega) := by
          rw [pointS j (by omega) (by omega)]
          congr 1
          omega
        rw [atS]
        exact (fans z).1
      have atS : point j=S[slot shared z.val+1]'(by cases shared <;> simp [slot] <;> omega) := by
        rw [pointS j (by omega) (by omega)]
        congr 1
        omega
      rw [atS]
      exact (fans z).2
    rcases link with ⟨hi,hj,apart⟩|⟨hi,hj,hjr⟩|⟨hj,hi,hir⟩|link|link
    · have ne : point i≠point j := fun same=>apart (point_inj same)
      rw [pointA i hi,pointA j hj] at ne ⊢
      exact inside _ (List.getElem_mem _) _ (List.getElem_mem _) ne
    · rw [pointA i hi,pointS j hj hjr]
      exact cross _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [pointA j hj,pointS i hi hir]
      exact (cross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    · exact joined i j link
    exact (joined j i link).symm
  exact fun i=>actual _ _ (edge i)

#print axioms cycle
end Erdos556External.C18SplicedCycle

namespace Erdos556External.C18SpliceClose
open SimpleGraph RamseyC9 Finset ActualCoreComponents C46TruncatedShore
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

private abbrev Family {n : Nat} (W : Finset (Fin n)) := {x : Fin n // x∈W.toList}

private def lift {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    List (Family W) :=
  L.attach.map fun x=>⟨x.val,mem_toList.mpr (support x.val x.property)⟩

private theorem project {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    (lift W L support).map Subtype.val=L := by
  simp [lift,List.map_map,Function.comp_def]

private theorem lift_len {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W) :
    (lift W L support).length=L.length := by simp [lift]

private theorem lift_get {n : Nat} (W : Finset (Fin n)) (L : List (Fin n)) (support : ∀ x∈L,x∈W)
    (i : Nat) (hi : i<(lift W L support).length) :
    (lift W L support)[i].val=L[i]'(by simpa only [lift_len] using hi) := by
  have hL : i<L.length := by simpa only [lift_len] using hi
  have equal := congrArg (fun M : List (Fin n)=>M[i]?) (project W L support)
  simpa only [List.getElem?_map,getElem?_pos (lift W L support) i hi,getElem?_pos L i hL,
    Option.map_some,Option.some.injEq] using equal

theorem cycle {n r k base t budget : Nat} (G : Graph n) {A S B : Finset (Fin n)}
    (T : Truncation A S r) (F : C32SpliceFans.Fans G T.picked B k) (outside : Disjoint (A∪S) B)
    (shape : C18SplicedCycle.Shape A.card r k) (room : 2*k ≤ r)
    (onA : ∀ x∈A,base ≤ G.degreeIn T.carrier.toList x)
    (onT : ∀ i : Fin r,A.card-budget/(t-i.val) ≤ (A.filter (G.Adj (T.take i))).card)
    (interior : 18 ≤ 2*base)
    (ranked : ∀ i : Fin r,18 ≤ max base (A.card-1+i.val)+(A.card-budget/(t-i.val))) :
    ExteriorBlockReduction.ContainsExact G 18 := by
  classical
  let C := F.contacts.toFinset
  let D := F.centres.toFinset
  let W := T.carrier∪D
  let V := Family W
  letI : Fintype V := List.Subtype.fintype W.toList
  let K : SimpleGraph V := (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈W.toList}
  have shrink : T.carrier⊆A∪S := by
    intro x hx
    rcases mem_union.mp hx with hA|hT
    · exact mem_union_left _ hA
    exact mem_union_right _ (T.picked_subset hT)
  have outsideD : D⊆B := fun _ hx=>F.onB _ (List.mem_toFinset.mp hx)
  have disjoint : Disjoint T.carrier D :=
    Finset.disjoint_of_subset_left shrink (Finset.disjoint_of_subset_right outsideD outside)
  have order : Fintype.card V=18 := by
    unfold V Family
    rw [family_order W.toList W.nodup_toList,Finset.length_toList]
    change (T.carrier∪D).card=18
    rw [Finset.card_union_of_disjoint disjoint,T.carrier_card]
    have dCard : D.card=k := (List.toFinset_card_of_nodup F.distinctCentres).trans F.centreCount
    rw [dCard]
    exact C18SplicedCycle.total shape
  let free := T.picked\C
  let SList := F.contacts++free.toList
  have onPicked (x : Fin n) (mem : x∈SList) : x∈T.picked := by
    rcases List.mem_append.mp mem with known|unused
    · exact F.onS _ known
    exact (mem_sdiff.mp (mem_toList.mp unused)).1
  have cSub : C⊆T.picked := fun _ hx=>F.onS _ (List.mem_toFinset.mp hx)
  have cCard : C.card=F.contacts.length := List.toFinset_card_of_nodup F.distinctContacts
  have sCount : SList.length=r := by
    unfold SList
    rw [List.length_append,Finset.length_toList]
    have pay := Finset.card_le_card cSub
    have fCard : free.card=r-C.card := by
      unfold free
      rw [card_sdiff,inter_eq_left.mpr cSub,T.picked_card]
    rw [fCard,←cCard,T.picked_card] at *
    omega
  have sDistinct : SList.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨F.distinctContacts,free.nodup_toList,fun x hx y hy eq=>
      (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr (eq ▸ hx))⟩
  have aSupport (x : Fin n) (hx : x∈A.toList) : x∈W :=
    mem_union_left _ (mem_union_left _ (mem_toList.mp hx))
  have sSupport (x : Fin n) (hx : x∈SList) : x∈W :=
    mem_union_left _ (mem_union_right _ (onPicked x hx))
  have bSupport (x : Fin n) (hx : x∈F.centres) : x∈W :=
    mem_union_right _ (List.mem_toFinset.mpr hx)
  let aList := lift W A.toList aSupport
  let sList := lift W SList sSupport
  let bList := lift W F.centres bSupport
  have aProject : aList.map Subtype.val=A.toList := project W _ _
  have sProject : sList.map Subtype.val=SList := project W _ _
  have bProject : bList.map Subtype.val=F.centres := project W _ _
  have aCount : aList.length=A.card := (lift_len W _ _).trans A.length_toList
  have sLen : sList.length=r := (lift_len W _ _).trans sCount
  have bCount : bList.length=k := (lift_len W _ _).trans F.centreCount
  have packed : (aList++sList++bList).Nodup := by
    apply List.Nodup.of_map (f:=Subtype.val)
    rw [List.map_append,List.map_append,aProject,sProject,bProject]
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨A.nodup_toList,sDistinct,?_⟩,F.distinctCentres,?_⟩
    · intro x hx y hy eq
      exact (Finset.disjoint_left.mp T.apart (mem_toList.mp hx) (eq.symm ▸ T.picked_subset (onPicked y hy)))
    · intro x hx y hy eq
      have hit : x∈T.carrier := by
        rcases List.mem_append.mp hx with aa|ss
        · exact mem_union_left _ (mem_toList.mp aa)
        exact mem_union_right _ (onPicked _ ss)
      exact Finset.disjoint_left.mp disjoint hit (eq.symm ▸ List.mem_toFinset.mpr hy)
  let X := aList.toFinset
  have xMem (v : V) : v∈X ↔ v.val∈A := by
    rw [List.mem_toFinset]
    constructor
    · intro h
      apply mem_toList.mp
      rw [←aProject]
      exact List.mem_map.mpr ⟨v,h,rfl⟩
    intro h
    have hit : v.val∈aList.map Subtype.val := by rw [aProject]; exact mem_toList.mpr h
    obtain ⟨u,mem,same⟩ := List.mem_map.mp hit
    exact Subtype.ext same ▸ mem
  have xCard : X.card=A.card := (List.toFinset_card_of_nodup
    (List.nodup_append.mp (List.nodup_append.mp packed).1).1).trans aCount
  let carry : Fin r ↪ V := ⟨fun i=>⟨T.take i,mem_toList.mpr (mem_union_left _
    (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))⟩,
    fun _ _ eq=>T.take.injective (congrArg Subtype.val eq)⟩
  have carryFresh (i : Fin r) : carry i∉X := fun h=>
    Finset.disjoint_left.mp T.apart ((xMem _).mp h) (T.into i)
  have carryCovers (v : V) (onPick : v.val∈T.picked) : ∃ i, carry i=v := by
    obtain ⟨i,_,same⟩ := mem_map.mp onPick
    exact ⟨i,Subtype.ext same⟩
  have degree (v : V) : K.degree v=G.degreeIn W.toList v.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (family_degree G W.toList W.nodup_toList v)
    unfold Erdos556External.TwoPathExtension.degree
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  have enoughA (v : V) (inX : v∈X) : base ≤ K.degree v := by
    have d0 := onA v.val ((xMem _).mp inX)
    rw [degree,C40SpliceRanking.degree_card]
    rw [C40SpliceRanking.degree_card] at d0
    exact d0.trans (card_le_card (Finset.filter_subset_filter _ (fun _ hx=>mem_union_left _ hx)))
  have enoughT (i : Fin r) : A.card-budget/(t-i.val) ≤ K.degree (carry i) := by
    have d0 := onT i
    rw [degree,C40SpliceRanking.degree_card]
    exact d0.trans (card_le_card (Finset.filter_subset_filter _ (fun _ hx=>mem_union_left _ (mem_union_left _ hx))))
  obtain ⟨rim,once,edge⟩ := C18PartialCycleClosure.close K order (by
    intro H le
    have hA (x : V) (hx : x∈X) : base ≤ H.degree x :=
      (enoughA x hx).trans (degree_le_of_le le)
    have hT (i : Fin r) : A.card-budget/(t-i.val) ≤ H.degree (carry i) :=
      (enoughT i).trans (degree_le_of_le le)
    rcases C40RankedShoreEdges.addable H X carry _ carryFresh hA hT interior
      (fun i=>by rw [xCard];exact ranked i) with ⟨clique,cross⟩|next
    · left
      have allowed : C18SplicedCycle.Shape aList.length sList.length bList.length := by
        rwa [aCount,sLen,bCount]
      refine C18SplicedCycle.cycle (shared:=F.shared) H aList sList bList allowed packed ?_ ?_
        (by rwa [bCount,sLen]) (fun hs=>bCount.trans (F.sharedOnly hs)) ?_
      · intro a ha b hb distinct
        exact clique a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) distinct
      · intro a ha b hb
        have hb' : b.val∈SList := by
          rw [←sProject]
          exact List.mem_map.mpr ⟨b,hb,rfl⟩
        obtain ⟨i,rfl⟩ := carryCovers b (onPicked _ hb')
        exact cross a (List.mem_toFinset.mpr ha) i
      intro i
      let j : Fin F.centres.length := ⟨i.val,lt_of_lt_of_eq i.isLt (lift_len W _ _)⟩
      have sizeJ := j.isLt
      have slotFin := C32SpliceFans.slot_lt F.contactCount F.sharedOnly (sizeJ.trans_eq F.centreCount)
      have contactBound : F.contacts.length≤2*k := by have h:=F.contactCount;omega
      have slotAt : C32SpliceFans.slot F.shared i.val+1<F.contacts.length := slotFin
      have enoughS : C32SpliceFans.slot F.shared i.val+1<r := by omega
      have onB : (bList[i.val]).val=F.centres[j.val] := lift_get W _ _ _ i.isLt
      have firstAt : (sList[C32SpliceFans.slot F.shared i.val]'(by rw [sLen]; have := i.isLt; omega)).val=
          (F.contacts[C32SpliceFans.slot F.shared j.val]'((Nat.lt_succ_self _).trans slotFin)) := by
        rw [lift_get]
        exact List.getElem_append_left ((Nat.lt_succ_self _).trans slotAt)
      have lastAt : (sList[C32SpliceFans.slot F.shared i.val+1]'(by rw [sLen]; have := i.isLt; omega)).val=
          (F.contacts[C32SpliceFans.slot F.shared j.val+1]'(slotFin)) := by
        rw [lift_get]
        exact List.getElem_append_left slotAt
      refine ⟨le ?_,le ?_⟩
      · change G.Adj (bList[i.val]).val (sList[C32SpliceFans.slot F.shared i.val]'(by rw [sLen]; have := i.isLt; omega)).val
        rw [onB,firstAt]
        exact (F.paired j).1
      change G.Adj (bList[i.val]).val (sList[C32SpliceFans.slot F.shared i.val+1]'(by rw [sLen]; have := i.isLt; omega)).val
      rw [onB,lastAt]
      exact (F.paired j).2
    exact Or.inr next)
  exact ⟨fun i=>(rim i).val,fun i j same=>once (Subtype.ext same),edge⟩

#print axioms cycle
end Erdos556External.C18SpliceClose


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reflect the ordinary cut or one of the two scarce-defect cuts on an actual side. -/
namespace Erdos556External.TeamC18OldCut

open RamseyC9 Even47Numerics EvenPaidNumerics
set_option autoImplicit false

def Residual (_d t a h : Nat) : Prop :=
  let V := a-t
  let r := 18-V
  3≤V ∧ 1≤r ∧ r≤t ∧ h+4≤V ∧ 2*(h/(t-r+1))+r≤V

instance (d t a h : Nat) : Decidable (Residual d t a h) := by
  unfold Residual
  infer_instance

def OrderedHead (d t a h : Nat) : Prop :=
  let V := a-t
  let r := 18-V
  3≤V ∧ 1≤r ∧ r≤t ∧ V+1≤2*(d-t) ∧ h<(t-r+1)*(d-t)

instance (d t a h : Nat) : Decidable (OrderedHead d t a h) := by
  unfold OrderedHead
  infer_instance

def OrderedTail (t a h : Nat) : Prop :=
  let V := a-t
  let r := 18-V
  ∀ i : Nat, 1 ≤ i → i < r → 2*(h/(t-r+i+1))+i<V

def SideWitness (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧
    (Residual d t a h ∨ OrderedHead d t a h ∧ OrderedTail t a h)

def Paid (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  paidCut f t a b≤f s ∨ SideWitness f s d t a b ∨ SideWitness f s d t b a

theorem Paid.swap {f : Nat→Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  intro h
  rcases h with standard|left|right
  · exact Or.inl (by rwa [paidCut_swap])
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

structure Certificate where
  reverseSide : Bool
  ordered : Bool
  budget : Nat

def tailTest (t a h : Nat) : Bool :=
  let V := a-t
  let r := 18-V
  (List.range (r-1)).all fun j=>decide (2*(h/(t-r+(j+1)+1))+(j+1)<V)

private theorem tail_sound {t a h : Nat} (test : tailTest t a h=true) :
    OrderedTail t a h := by
  intro i positive before
  unfold tailTest at test
  let V := a-t
  let r := 18-V
  have h := List.all_eq_true.mp test (i-1) (List.mem_range.mpr (by omega))
  rw [show i-1+1=i by omega] at h
  exact of_decide_eq_true h

def sideCheck (f : Nat→Nat) (s d t a b : Nat) (ordered : Bool) (h : Nat) : Bool :=
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (if ordered then decide (OrderedHead d t a h) && tailTest t a h
     else decide (Residual d t a h))

private theorem side_sound {f : Nat→Nat} {s d t a b : Nat} {ordered : Bool} {h : Nat}
    (ok : sideCheck f s d t a b ordered h=true) : SideWitness f s d t a b := by
  obtain ⟨paid,check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨h,of_decide_eq_true paid,?_⟩
  cases ordered
  · exact Or.inl (of_decide_eq_true check)
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
  exact Or.inr ⟨of_decide_eq_true head,tail_sound tail⟩

def reflects (f : Nat→Nat) (s d t a b : Nat) (extra : Option Certificate) : Bool :=
  decide (paidCut f t a b≤f s) ||
    match extra with
    | none => false
    | some c =>
      if c.reverseSide then sideCheck f s d t b a c.ordered c.budget
      else sideCheck f s d t a b c.ordered c.budget

theorem sound {f : Nat→Nat} {s d t a b : Nat} {extra : Option Certificate}
    (ok : reflects f s d t a b extra=true) : Paid f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with ordinary|extraOk
  · exact Or.inl (of_decide_eq_true ordinary)
  cases extra with
  | none => exact (Bool.false_ne_true extraOk).elim
  | some c =>
    cases c with
    | mk reverseSide ordered budget =>
      cases reverseSide
      · exact Or.inr (Or.inl (side_sound extraOk))
      exact Or.inr (Or.inr (side_sound extraOk))

private theorem side_actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 18)
    (witness : SideWitness f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨h,paid,mode⟩ := witness
  let r := 18-A.length
  rcases mode with ordinary|⟨head,tail⟩
  · have data := ordinary
    change 3≤(A++S).length-S.length ∧ _ at data
    simp only [List.length_append,Nat.add_sub_cancel] at data
    obtain ⟨size,large,space,small,remaining⟩ := data
    change 1≤r at large
    have target : A.length+r=18 := by dsimp [r] at *;omega
    have absence : ¬ExteriorBlockReduction.ContainsExact G (A.length+r) := by rwa [target]
    exact (EvenSeparatorPaidCut.by_deficit G A S B once noCross
      size space small remaining right absence).trans paid
  have data := head
  change 3≤(A++S).length-S.length ∧ _ at data
  simp only [List.length_append,Nat.add_sub_cancel] at data
  obtain ⟨size,large,space,strong,first⟩ := data
  change 1≤r at large
  let k := r-1
  have eq : k+1=r := by dsimp [k];omega
  have target : A.length+(k+1)=18 := by rw [eq];dsimp [r] at *;omega
  have absence : ¬ExteriorBlockReduction.ContainsExact G (A.length+(k+1)) := by rwa [target]
  have tail' : ∀ j,1≤j → j<k+1 →
      2*(h/(S.length-(k+1)+j+1))+j<A.length := by
    intro j lower upper
    rw [eq] at *
    unfold OrderedTail at tail
    simpa only [List.length_append,Nat.add_sub_cancel] using
      tail j lower (by simpa only [List.length_append,Nat.add_sub_cancel] using upper)
  exact (EvenSeparatorPaidCut.by_rank G A S B once noCross degree size
    (by rwa [eq]) strong (by rwa [eq]) tail' right absence).trans paid

theorem actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 18)
    (certificate : Paid f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  rcases certificate with plain|improveLeft|improveRight
  · exact (EvenPaidSeparator.bound G A S B once noCross f left right).trans plain
  · exact side_actual G A S B once noCross
      (fun x hx=>degree x (List.mem_append_left _ (List.mem_append_left _ hx)))
      right avoid improveLeft
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have onOther : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm (List.perm_append_comm (l₁:=S) (l₂:=A)),
      List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have move : SideWitness f s d S.length (B++S).length (S++A).length := by
    simpa only [List.length_append,Nat.add_comm] using improveRight
  have upper := side_actual G B S A (swap.nodup_iff.mpr once)
    (fun y hy x hx e=>noCross x hx y hy (G.symmetric e))
    (fun x hx=>by
      have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
      rw [agree]
      exact degree x (swap.subset (List.mem_append_left _ (List.mem_append_left _ hx))))
    onOther avoid move
  rwa [G.edgeCountIn_perm swap] at upper

#print axioms sound
#print axioms actual
end Erdos556External.TeamC18OldCut

namespace Erdos556External.TeamC18LocalPaid
open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion SimpleGraph
open scoped Classical BigOperators
set_option autoImplicit false

open C18PartialCycleClosure
universe u

private theorem complete {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=18)
    (choose_edge : ∀ H : SimpleGraph V,G≤H → (¬ ∀ x y : V,x≠y → H.Adj x y) →
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ 18≤H.degree u+H.degree v) : CycleOrder G := by
  classical
  apply close G size
  intro H covered
  by_cases full : ∀ x y : V,x≠y → H.Adj x y
  · let index : Fin 18 ≃ V := (Fin.castOrderIso size.symm).toEquiv.trans (Fintype.equivFin V).symm
    exact Or.inl ⟨index,index.injective,fun i=>full _ _ (fun same=>by
      have equal := congrArg Fin.val (index.injective same)
      rw [Fin.val_add] at equal
      change i.val=(i.val+1)%18 at equal
      have := i.isLt
      omega)⟩
  exact Or.inr (choose_edge H covered full)

private theorem transport {n : Nat} (A : List (Fin n)) (unique : A.Nodup) :
    A.toFinset.toList.Perm A := by
  apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList unique).mpr
  intro x
  simp

theorem engine {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup) (separation : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d budget capB : Nat} (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (checked : C46ClosureNumbers.Numeric 18 A.length (18-A.length) S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB)
    (absent : ¬ExteriorBlockReduction.ContainsExact G 18) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  obtain ⟨distinctA,distinctS,apart⟩ := List.nodup_append.mp (List.nodup_append.mp unique).1
  let U := A.toFinset
  let V := S.toFinset
  let r := 18-A.length
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup distinctA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup distinctS
  have separate : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x xA xS
    exact apart x (List.mem_toFinset.mp xA) x (List.mem_toFinset.mp xS) rfl
  have sameUnion : (U∪V).toList.Perm (A++S) := by
    apply (List.perm_ext_iff_of_nodup (U∪V).nodup_toList (List.nodup_append.mp unique).1).mpr
    intro x
    simp [U,V]
  have minimum (x : Fin n) (inside : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA := List.mem_toFinset.mp inside
    have known := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (separation x inA),Nat.add_zero] at known
    have same : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x := sameUnion.countP_eq _
    rwa [same]
  apply EvenSeparatorDeficit.bound G A S B unique separation right
  by_contra! few
  change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ x∈V,(missed G U x).card)≤budget at few
  have cross : (∑ x∈V,(missed G U x).card)≤budget := by omega
  obtain ⟨size,space,interior,outer,rank⟩ := checked
  change A.length+r=18 at size
  change r≤S.length at space
  have room : r≤V.card := by rwa [sizeV]
  obtain ⟨T,choose⟩ := C46TruncatedShore.prepare (r:=r) (target:=18) G U V separate room minimum cross
    (by simpa only [sizeV] using interior) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using rank i)
  have order : Fintype.card T.Vertices=18 := by rw [T.order,sizeU,size]
  obtain ⟨rim,once,edges⟩ := complete (T.graph G) order choose
  apply absent
  refine ⟨Subtype.val ∘ rim,?_ ,?_⟩
  · intro i j same
    exact once (Subtype.ext same)
  intro i
  have successor : Erdos556.next i=i+1 := by
    apply Fin.ext
    change (i.val+1)%18=(i.val+1)%18
    rfl
  rw [successor]
  exact edges i

#print axioms engine
end Erdos556External.TeamC18LocalPaid

namespace Erdos556External.TeamC18SplicedPaid
open RamseyC9 Finset ActualCoreComponents Even47Numerics C46TruncatedShore C32SpliceFans
open scoped Classical BigOperators
set_option autoImplicit false

def Numeric (q r k t d budget : Nat) : Prop :=
  C18SplicedCycle.Shape q r k ∧ 2*k ≤ r ∧ r ≤ t ∧ 18 ≤ 2*(d-(t-r)) ∧
    ∀ i : Fin r,18 ≤ max (d-(t-r)) (q-1+i.val)+(q-budget/(t-i.val))

instance (q r k t d budget : Nat) : Decidable (Numeric q r k t d budget) := by
  unfold Numeric
  infer_instance

private theorem union_perm {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    (A.toFinset∪S.toFinset).toList.Perm (A++S) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) once).mpr
  intro x
  simp

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d r k budget capB rawCap goal : Nat}
    (degree : ∀ x∈A,d ≤ G.degreeIn (A++S++B) x)
    (verified : Numeric A.length r k S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+pairs (A++S).length-pairs S.length-(budget+1)≤goal)
    (sparse : pairs (A++S).length+rawCap+(S.length-r)*B.length+allowance k r B.length≤goal)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 18) : G.edgeCountIn (A++S++B)≤goal := by
  classical
  by_contra! above
  have below : EvenSeparatorDeficit.deficit G A S≤budget := by
    by_contra! excessive
    exact (not_lt_of_ge ((EvenSeparatorDeficit.bound G A S B once noCross right excessive).trans price)) above
  obtain ⟨onceSides,onceB,sideB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,sideS⟩ := List.nodup_append.mp onceSides
  let U := A.toFinset
  let V := S.toFinset
  let W := B.toFinset
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup onceA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup onceS
  have sizeW : W.card=B.length := List.toFinset_card_of_nodup onceB
  have apart : Disjoint U V := Finset.disjoint_left.mpr (fun x hx hy=>
    sideS x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)
  have outside : Disjoint (U∪V) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply sideB x _ x (List.mem_toFinset.mp hy) rfl
    rcases mem_union.mp hx with hi|hj
    · exact List.mem_append_left _ (List.mem_toFinset.mp hi)
    exact List.mem_append_right _ (List.mem_toFinset.mp hj)
  have low (x : Fin n) (hx : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA : x∈A := List.mem_toFinset.mp hx
    have enough := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x inA),Nat.add_zero] at enough
    have agree : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x :=
      (union_perm A S onceSides).countP_eq _
    rwa [agree]
  have missed : (∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget := by
    change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget at below
    omega
  obtain ⟨shape,room,space,big,ranked⟩ := verified
  obtain ⟨T,onA,onT⟩ := C40SpliceRanking.prepare (r:=r) (d:=d) G U V apart
    (by simpa only [sizeV] using space) low missed
  let unused := V\T.picked
  have unusedCard : unused.card=S.length-r := by
    unfold unused
    rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card,sizeV]
  have row (x : Fin n) : G.degreeIn S x≤(T.picked.filter (G.Adj x)).card+(S.length-r) := by
    have valid : V.toList.Perm S := (List.perm_ext_iff_of_nodup V.nodup_toList onceS).mpr (by simp [V])
    have agree : G.degreeIn S x=G.degreeIn V.toList x := (valid.countP_eq _).symm
    rw [agree,C40SpliceRanking.degree_card]
    have split : V.filter (G.Adj x)⊆T.picked.filter (G.Adj x)∪unused.filter (G.Adj x) := by
      intro y selected
      obtain ⟨side,adj⟩ := mem_filter.mp selected
      by_cases onT : y∈T.picked
      · exact mem_union_left _ (mem_filter.mpr ⟨onT,adj⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨side,onT⟩,adj⟩)
    exact (card_le_card split).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans_eq unusedCard) _))
  have pay := Finset.sum_le_sum (s:=W) (fun x _=>row x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,sizeW] at pay
  have partition := G.edgeCountIn_append (A++S) B
  rw [CutEdgeBudget.cross_symmetric] at partition
  have sameSum : (B.map (G.degreeIn (A++S))).sum=(B.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x onB
    have noA : ∀ y∈A,¬G.Adj x y := fun y hy hit=>noCross y hy x onB (G.symmetric hit)
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G A x noA,Nat.zero_add]
  rw [sameSum,←List.sum_toFinset (G.degreeIn S) onceB] at partition
  have pairCap : G.edgeCountIn (A++S)≤pairs (A++S).length := by
    have exactCount := EdgeDeficitBudget.edges_partition G (A++S) onceSides
    rw [Even47GraphCaps.pairs_eq_choose]
    omega
  have many : allowance k T.picked.card W.card < ∑ x∈W,(T.picked.filter (G.Adj x)).card := by
    rw [T.picked_card,sizeW]
    rw [Nat.mul_comm B.length] at pay
    change (∑ x∈W,G.degreeIn S x)≤(∑ x∈W,(T.picked.filter (G.Adj x)).card)+(S.length-r)*B.length at pay
    change G.edgeCountIn (A++S++B)=G.edgeCountIn (A++S)+G.edgeCountIn B+(∑ x∈W,G.degreeIn S x) at partition
    omega
  obtain ⟨F⟩ := C32SpliceFans.recruit G T.picked W (C18SplicedCycle.insert_count shape) many
  apply avoid
  refine C18SpliceClose.cycle (t:=S.length) (budget:=budget) G T F outside (by rwa [sizeU]) room ?_ ?_ big ?_
  · simpa only [sizeV] using onA
  · simpa only [sizeV] using onT
  simpa only [sizeU] using ranked

#print axioms bound
end Erdos556External.TeamC18SplicedPaid

namespace Erdos556External.TeamC18CutCheck

open RamseyC9 Even47Numerics
set_option autoImplicit false

def Local (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  f b+pairs a-pairs t-(h+1)≤f s ∧ C46ClosureNumbers.Numeric 18 (a-t) (18-(a-t)) t d h

def Spliced (f : Nat → Nat) (s d t a b r k h : Nat) : Prop :=
  f b+pairs a-pairs t-(h+1)≤f s ∧
  pairs a+f (b-t)+(t-r)*(b-t)+C32SpliceFans.allowance k r (b-t)≤f s ∧
  TeamC18SplicedPaid.Numeric (a-t) r k t d h

inductive SideCertificate where
  | local (budget : Nat)
  | spliced (retained inserts budget : Nat)

def Valid (f : Nat → Nat) (s d t a b : Nat) : SideCertificate → Prop
  | .local h => Local f s d t a b h
  | .spliced r k h => Spliced f s d t a b r k h

instance (f : Nat → Nat) (s d t a b : Nat) (c : SideCertificate) : Decidable (Valid f s d t a b c) := by
  cases c <;> unfold Valid Local Spliced <;> infer_instance

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ c, Valid f s d t a b c

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  TeamC18OldCut.Paid f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

theorem Paid.swap {f : Nat → Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  rintro (old|left|right)
  · exact Or.inl old.swap
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

inductive Certificate where
  | historical (reverse : Bool) (budget : Nat)
  | extra (reverse : Bool) (side : SideCertificate)

def reflects (f : Nat → Nat) (s d t a b : Nat) : Option Certificate → Bool
  | none => TeamC18OldCut.reflects f s d t a b none
  | some (.historical reverse h) =>
    TeamC18OldCut.reflects f s d t a b (some ⟨reverse,false,h⟩) ||
    TeamC18OldCut.reflects f s d t a b (some ⟨reverse,true,h⟩)
  | some (.extra reverse c) =>
    if reverse then decide (Valid f s d t b a c) else decide (Valid f s d t a b c)

theorem reflected {f : Nat → Nat} {s d t a b : Nat} {c : Option Certificate}
    (ok : reflects f s d t a b c=true) : Paid f s d t a b := by
  rcases c with _|cert
  · exact Or.inl (TeamC18OldCut.sound (extra := none) ok)
  cases cert with
  | historical reverse h =>
    rcases Bool.or_eq_true_iff.mp ok with simple|ranked
    · exact Or.inl (TeamC18OldCut.sound (extra := some ⟨reverse,false,h⟩) simple)
    exact Or.inl (TeamC18OldCut.sound (extra := some ⟨reverse,true,h⟩) ranked)
  | extra reverse cert =>
    cases reverse
    · exact Or.inr (Or.inl ⟨cert,of_decide_eq_true ok⟩)
    exact Or.inr (Or.inr ⟨cert,of_decide_eq_true ok⟩)

#print axioms reflected
end Erdos556External.TeamC18CutCheck

/-! Christian Hissibini, private candidate. The minimal induced graph
uses only these hereditary bounds. The schedule may vary with order. -/
namespace Erdos556External.TeamC18Profile

open Even47Numerics
open EvenPaidNumerics (paidCut degreeFloor)
set_option autoImplicit false

abbrev Payment := (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Prop

structure Profile (k : Nat) (paid : Payment) where
  cap : Nat → Nat
  degree : Nat → Nat
  links : Nat → Nat
  small : ∀ s, s≤base k → s≠34 → smallCap k s≤cap s
  step : ∀ s, base k<s → s≤order k → s≠35 → cap (s-1)+(degree s-1)≤cap s
  triangle : ∀ s, base k<s → s≤order k → s≠35 → triangleCap k s≤cap s
  linksBound : ∀ s, base k<s → s≤order k → s≠35 → links s≤18
  cut : ∀ s t a b, base k<s → s≤order k → s≠35 → t<links s → a+b=s+t →
    degree s+1≤a → degree s+1≤b → paid cap s (degree s) t a b
  terminal : 3*cap (order k)<pairs (order k)

  exceptional34 : cap 34=280
  exceptional35 : cap 35=290

end Erdos556External.TeamC18Profile

namespace Erdos556External.TeamC18CutTables
open TeamC18CutCheck
set_option autoImplicit false
set_option maxRecDepth 32768

private def entries : Array (List (Nat × Nat × Certificate)) := #[
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(7,18,.historical false 1), (7,19,.extra false (.local 11)), (8,18,.extra false (.local 3)), (8,19,.extra false (.local 12)), (8,20,.extra false (.local 23)), (8,21,.extra false (.local 36)), (9,18,.extra false (.local 5)), (9,19,.extra false (.local 13)), (9,20,.extra false (.local 23)), (9,21,.extra false (.local 35)), (9,22,.extra false (.local 49))],
  [(8,18,.historical false 1), (8,19,.extra false (.local 9)), (9,18,.extra false (.local 4)), (9,19,.extra false (.local 11)), (9,20,.extra false (.local 20)), (9,21,.extra false (.local 31)), (9,22,.extra false (.local 44))],
  [(8,19,.extra false (.local 6)), (9,18,.extra false (.local 3)), (9,19,.extra false (.local 9)), (9,20,.extra false (.local 17))],
  [(9,18,.extra false (.local 2)), (9,19,.extra false (.local 7)), (9,20,.extra false (.local 14))],
  [(9,16,.extra false (.spliced 9 2 2)), (9,17,.extra false (.spliced 9 1 2)), (9,18,.extra false (.local 4)), (9,19,.extra false (.local 8)), (9,20,.extra false (.local 14))],
  [(9,17,.extra false (.spliced 9 1 5)), (9,18,.extra false (.local 6)), (9,19,.extra false (.local 9)), (9,20,.extra false (.local 14))],
  [(8,17,.extra false (.spliced 8 1 1)), (8,18,.extra false (.local 2)), (8,19,.historical false 5), (9,17,.extra false (.spliced 9 1 1)), (9,18,.extra false (.spliced 8 1 10)), (9,19,.extra false (.local 12)), (9,20,.extra false (.local 16))],
  [(8,18,.historical false 5), (8,19,.historical false 7), (9,18,.extra false (.local 5)), (9,19,.extra false (.local 15)), (9,20,.extra false (.local 18))],
  [(8,18,.historical false 0), (8,19,.historical false 10), (9,18,.historical false 2), (9,19,.extra false (.local 10)), (9,20,.extra false (.local 21))],
  [(8,19,.historical false 5), (9,18,.historical false 1), (9,19,.extra false (.local 7)), (9,20,.extra false (.local 16)), (9,21,.extra false (.local 28))],
  [(9,18,.historical false 0), (9,19,.extra false (.local 6)), (9,20,.extra false (.local 13))],
  [(9,18,.historical false 0), (9,19,.extra false (.local 5)), (9,20,.extra false (.local 12))],
  [(9,18,.historical false 1), (9,19,.extra false (.local 5))],
  [(9,19,.historical false 5)],
  [(9,19,.historical false 3)],
  [(9,19,.historical false 2)],
  [(9,19,.historical false 0)],
  [],
  [(10,19,.historical false 2), (10,20,.extra false (.local 8))],
  [],
  [],
  [],
  [],
  [(11,20,.historical false 3), (11,21,.extra false (.local 9))],
  [],
  [],
  [],
  [],
  [(12,21,.historical false 3)],
  [],
  [],
  [],
  [],
  [],
]

def evidence (s t a : Nat) : Option Certificate :=
  ((entries[s]?.getD []).find? (fun e => e.1=t && e.2.1=a)).map (fun e => e.2.2)

end Erdos556External.TeamC18CutTables
namespace Erdos556External.C18ProfileTables
set_option autoImplicit false
private def capRows : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 137, 139, 142, 146, 151, 157, 164, 172, 181, 191, 202, 214, 227, 241, 256, 272, 280, 290, 302, 314, 327, 341, 353, 366, 378, 391, 404, 417, 430, 443, 456, 470, 484, 498, 512, 526, 540, 555, 570, 585, 600, 615, 631, 647, 663, 679, 695, 712, 729, 746, 763, 781]
def cap (s : Nat) : Nat := capRows[s]?.getD 0
private def degreeRows : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19]
def degree (s : Nat) : Nat := degreeRows[s]?.getD 0
private def linksRows : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10, 10, 10, 11, 12, 10, 10, 11, 12, 13, 10, 11, 12, 13, 10]
def links (s : Nat) : Nat := linksRows[s]?.getD 0
end Erdos556External.C18ProfileTables

/-! The hereditary cut schedule is checked separately from the detour search. -/
namespace Erdos556External.TeamC18CutRows

open Even47Numerics TeamC18CutTables
local notation "values" => C18ProfileTables.cap
local notation "degrees" => C18ProfileTables.degree
local notation "linkCap" => C18ProfileTables.links
open EvenPaidNumerics (paidCut)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def firstSide (d t : Nat) : Nat := max (t+1) (d+1)

def checkedCut (s t : Nat) : Bool :=
  let d := degrees s
  (List.range ((s+t)/2+1-firstSide d t)).all fun j =>
    let a := firstSide d t+j
    decide (paidCut values t a (s+t-a)≤values s) ||
      TeamC18CutCheck.reflects values s d t a (s+t-a) (evidence s t a)

def Bounds (s : Nat) : Prop :=
  values (s-1)+(degrees s-1)≤values s ∧
    triangleCap 9 s≤values s ∧ linkCap s≤18 ∧ linkCap s≤degrees s+1

instance (s : Nat) : Decidable (Bounds s) := by
  unfold Bounds
  infer_instance

def row (s : Nat) : Bool :=
  if s=34 then decide (values s=280)
  else if s=35 then decide (values s=290)
  else if s≤base 9 then decide (smallCap 9 s≤values s)
  else decide (Bounds s) && (List.range (linkCap s)).all (checkedCut s)

def from_rows (rows : ∀ s : Fin 70, row s.val=true)
    (last : 3*values (order 9)<pairs (order 9)) : TeamC18Profile.Profile 9 TeamC18CutCheck.Paid := by
  have atRow (s : Nat) (inside : s≤order 9) : row s=true :=
    rows ⟨s,by change s≤69 at inside; omega⟩
  have above (s : Nat) (lower : base 9<s) (upper : s≤order 9) (regular : s≠35) :
      (decide (Bounds s) && (List.range (linkCap s)).all (checkedCut s))=true := by
    have notBase : s≠34 := by change 34<s at lower;omega
    simpa only [row,ite_eq_right notBase,ite_eq_right regular,ite_eq_right (Nat.not_le.mpr lower)]
      using atRow s upper
  have budgets (s : Nat) (lower : base 9<s) (upper : s≤order 9) (regular : s≠35) : Bounds s :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (above s lower upper regular)).1
  have sorted (s t a b : Nat) (lower : base 9<s) (upper : s≤order 9) (regular : s≠35)
      (few : t<linkCap s) (mass : a+b=s+t) (room : degrees s+1≤a) (ordered : a≤b) :
      TeamC18CutCheck.Paid values s (degrees s) t a b := by
    have allCuts := (Bool.and_eq_true_iff.mp (above s lower upper regular)).2
    have testCut := List.all_eq_true.mp allCuts t (List.mem_range.mpr few)
    have linksBound := (budgets s lower upper regular).2.2.2
    have startBound : firstSide (degrees s) t≤a := by
      unfold firstSide
      exact Nat.max_le.mpr ⟨by omega,room⟩
    have endBound : a≤(s+t)/2 := by omega
    unfold checkedCut at testCut
    have test := List.all_eq_true.mp testCut (a-firstSide (degrees s) t)
      (List.mem_range.mpr (by omega))
    dsimp only at test
    rw [show firstSide (degrees s) t+(a-firstSide (degrees s) t)=a by omega,
      show s+t-a=b by omega] at test
    rcases Bool.or_eq_true_iff.mp test with direct|checked
    · exact Or.inl (Or.inl (of_decide_eq_true direct))
    exact TeamC18CutCheck.reflected checked
  exact
    { cap := values
      degree := degrees
      links := C18ProfileTables.links
      small := by
        intro s inside notBase
        have within : s≤order 9 := by change s≤34 at inside;change s≤69;omega
        have regular : s≠35 := by change s≤34 at inside;omega
        have test := atRow s within
        have paid : decide (smallCap 9 s≤values s)=true := by
          simpa only [row,ite_eq_right notBase,ite_eq_right regular,ite_eq_left inside] using test
        exact of_decide_eq_true paid
      step := fun s lower upper regular => (budgets s lower upper regular).1
      triangle := fun s lower upper regular => (budgets s lower upper regular).2.1
      linksBound := fun s lower upper regular => (budgets s lower upper regular).2.2.1
      cut := by
        intro s t a b lower upper regular few mass left right
        by_cases ordered : a≤b
        · exact sorted s t a b lower upper regular few mass left ordered
        exact (sorted s t b a lower upper regular few (by omega) right (by omega)).swap
      terminal := last
      exceptional34 := by
        have test := atRow 34 (by decide)
        change decide (values 34=280)=true at test
        exact of_decide_eq_true test
      exceptional35 := by
        have test := atRow 35 (by decide)
        change decide (values 35=290)=true at test
        exact of_decide_eq_true test }

#print axioms from_rows
end Erdos556External.TeamC18CutRows

/-! Christian Hissibini, private. The finite even recurrence recruits a
genuine triangle and the scheduled connectivity in a minimal induced subgraph of
one colour. All orders used in the cut check are actual shore sizes,
before applying the numerical padding theorem. -/
namespace Erdos556External.TeamC18Core

open Erdos556 RamseyC9 SimpleGraph Even47Numerics Even47GraphCaps
open Erdos556.OddWindows
open TeamC18Profile (Payment)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem small_actual {N k : Nat} (large : 3≤k)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*k) colour)
    (xs : List (Fin N)) (distinct : xs.Nodup) (small : xs.length≤base k) :
    (colourGraph colour sym c).edgeCountIn xs≤smallCap k xs.length := by
  let G := colourGraph colour sym c
  let label : Fin xs.length → Fin N := fun i=>xs[i.val]
  have injective : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have avoid : ¬ExteriorBlockReduction.ContainsExact (G.induced label) (2*k) := by
    intro cycle
    obtain ⟨vertices,nd,edges⟩ := ExteriorBlockReduction.exact_cycle_of_induced G label injective cycle
    exact absence ⟨vertices,nd,c,fun i=>(edges i).2⟩
  have cap := small_bound (G.induced label) large small avoid
  have listed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  rwa [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed] at cap

structure Core {k : Nat} {paid : Payment} (colour : Erdos556.EdgeColouring (order k)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (profile : TeamC18Profile.Profile k paid) where
  vertices : List (Fin (order k))
  distinct : vertices.Nodup
  lower : base k<vertices.length
  upper : vertices.length≤order k
  regular : vertices.length≠35
  avoids : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 18
  above : profile.cap vertices.length<(colourGraph colour sym c).edgeCountIn vertices
  proper : ∀ xs : List (Fin (order k)),xs.Nodup → xs.length<vertices.length →
    (colourGraph colour sym c).edgeCountIn xs≤profile.cap xs.length
  degree : ∀ x∈vertices,profile.degree vertices.length≤(colourGraph colour sym c).degreeIn vertices x

def Core.graph {k : Nat} {paid : Payment} {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC18Profile.Profile k paid} (K : Core colour sym c profile) :
    SimpleGraph {v : Fin (order k) // v∈K.vertices} :=
  (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}

def CutEngine (paid : Payment) : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {f : Nat→Nat} {s d : Nat},
      (∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x) →
      G.edgeCountIn (A++S)≤f (A++S).length →
      G.edgeCountIn (S++B)≤f (S++B).length →
      G.edgeCountIn A≤f A.length →
      G.edgeCountIn B≤f B.length →
      ¬ExteriorBlockReduction.ContainsExact G 18 →
      paid f s d S.length (A++S).length (S++B).length →
      G.edgeCountIn (A++S++B)≤f s

private theorem Core.no_partition {k : Nat} {paid : Payment} (cut : CutEngine paid)
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC18Profile.Profile k paid} (K : Core colour sym c profile)
    (S A B : List (Fin (order k))) (few : S.length<profile.links K.vertices.length)
    (cover : (A++S++B).Perm K.vertices) (first : A≠[]) (last : B≠[])
    (noCross : ∀ x∈A,∀ y∈B,¬(colourGraph colour sym c).Adj x y) :
    False := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B last
  have dx := K.degree x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have dy := K.degree y (cover.subset (List.mem_append_right (A++S) hy))
  have left := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices A S B cover noCross x hx dx
  have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have swap : (B++S).Perm (S++B) := List.perm_append_comm
  have exchanged : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
  have right := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices B S A
    (exchanged.trans cover) (fun a ha b hb edge=>noCross b hb a ha (G.symmetric edge)) y hy dy
  change profile.degree s+1≤A.length+S.length at left
  change profile.degree s+1≤B.length+S.length at right
  have mass := cover.length_eq
  simp only [List.length_append] at mass
  have aPos := List.length_pos_iff.mpr first
  have bPos := List.length_pos_iff.mpr last
  have nd := cover.nodup_iff.mpr K.distinct
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using nd
  have aCap := K.proper (A++S) (List.nodup_append.mp nd).1
    (by rw [List.length_append];omega)
  have bCap := K.proper (S++B) (List.nodup_append.mp reassoc).2.1
    (by rw [List.length_append];omega)
  have limit := profile.cut s S.length (A.length+S.length) (S.length+B.length)
    K.lower K.upper K.regular (by omega) (by omega) (by omega) (by omega)
  have cert : paid profile.cap s (profile.degree s) S.length
      (A++S).length (S++B).length := by simpa only [List.length_append] using limit
  have localDegree (x : Fin (order k)) (mem : x∈A++S++B) :
      profile.degree s≤G.degreeIn (A++S++B) x := by
    have known := K.degree x (cover.subset mem)
    have credit : G.degreeIn (A++S++B) x=G.degreeIn K.vertices x := cover.countP_eq _
    rw [credit]
    exact known
  have rawA := K.proper A (List.nodup_append.mp (List.nodup_append.mp nd).1).1 (by omega)
  have rawB := K.proper B (List.nodup_append.mp nd).2.1 (by omega)
  have graphBound := cut G A S B nd noCross localDegree aCap bCap rawA rawB K.avoids cert
  rw [G.edgeCountIn_perm cover] at graphBound
  exact (not_lt_of_ge graphBound) K.above

theorem Core.connected_after_deletion {k : Nat} {paid : Payment} (large : 9≤k)
    (cut : CutEngine paid)
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC18Profile.Profile k paid} (K : Core colour sym c profile) :
    ∀ D : Set {v : Fin (order k) // v∈K.vertices},D.ncard<profile.links K.vertices.length → (K.graph.induce Dᶜ).Connected := by
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)) K.vertices K.distinct
    (by
      have upper := profile.linksBound K.vertices.length K.lower K.upper K.regular
      have h := K.lower
      unfold base at h
      omega)
  exact Core.no_partition cut K

theorem Core.cycle_to_colour {k : Nat} {paid : Payment}
    {colour : Erdos556.EdgeColouring (order k)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} {profile : TeamC18Profile.Profile k paid} (K : Core colour sym c profile)
    (witness : (ActualOddBase.labelled K.graph).HasCycleLength (2*k)) :
    MonochromaticCycle (2*k) colour := by
  obtain ⟨cycle,distinct,rim⟩ := witness
  let V := {v : Fin (order k) // v∈K.vertices}
  let actual : Fin (2*k) → Fin (order k) := fun i=>((Fintype.equivFin V).symm (cycle i)).val
  refine ⟨actual,?_,c,fun i=>(rim i).2⟩
  intro i j same
  exact distinct ((Fintype.equivFin V).symm.injective (Subtype.ext same))

def GraphCap (n cap : Nat) : Prop :=
  ∀ H : RamseyC9.Graph n, ¬ ExteriorBlockReduction.ContainsExact H 18 → H.edgeCount≤cap

private theorem exceptional_actual {N n cap : Nat} (G : RamseyC9.Graph N)
    (xs : List (Fin N)) (distinct : xs.Nodup) (size : xs.length=n)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 18) (hard : GraphCap n cap) :
    G.edgeCountIn xs≤cap := by
  let label : Fin xs.length → Fin N := fun i=>xs[i.val]
  have injective : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have noCycle : ¬ExteriorBlockReduction.ContainsExact (G.induced label) 18 := by
    intro cycle
    exact avoid (ExteriorBlockReduction.exact_cycle_of_induced G label injective cycle)
  have capped : GraphCap xs.length cap := by
    rw [size]
    exact hard
  have listed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have bound := capped (G.induced label) noCycle
  rwa [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed] at bound

theorem recruit {k : Nat} {paid : Payment} (exactK : k=9) (cap34 : GraphCap 34 280)
    (cap35 : GraphCap 35 290) (profile : TeamC18Profile.Profile k paid)
    (colour : Erdos556.EdgeColouring (order k)) (sym : ∀ x y,colour x y=colour y x)
    (absence : ¬MonochromaticCycle (2*k) colour) :
    ∃ c : Fin 3,∃ K : Core colour sym c profile,
      ∃ triangle : Path K.graph.Adj 3,K.graph.Adj (triangle.vertex 2) (triangle.vertex 0) := by
  classical
  let G := fun c : Fin 3=>colourGraph colour sym c
  let N := order k
  have partition := DominantColourDensity.actual_edge_partition colour sym
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=N*(N-1) at partition
  have terminal := profile.terminal
  unfold pairs at terminal
  have dominant : ∃ c,profile.cap N<(G c).edgeCount := by
    by_cases zero : profile.cap N<(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : profile.cap N<(G 1).edgeCount
    · exact ⟨1,one⟩
    exact ⟨2,by change 3*profile.cap N<N*(N-1)/2 at terminal;omega⟩
  obtain ⟨c,density⟩ := dominant
  let P (s : Nat) := ∃ xs : List (Fin N),xs.Nodup ∧ xs.length=s ∧ profile.cap s<(G c).edgeCountIn xs
  have possible : ∃ s,P s := by
    refine ⟨N,List.finRange N,List.nodup_finRange N,List.length_finRange,?_⟩
    rwa [Graph.edgeCountIn_finRange]
  let s := Nat.find possible
  obtain ⟨xs,nd,size,above⟩ := Nat.find_spec possible
  change xs.length=s at size
  change profile.cap s<(G c).edgeCountIn xs at above
  have proper (ys : List (Fin N)) (distinct : ys.Nodup) (shorter : ys.length<s) :
      (G c).edgeCountIn ys≤profile.cap ys.length := by
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min possible shorter ⟨ys,distinct,rfl,excess⟩
  have no18 : ¬ExteriorBlockReduction.ContainsExact (G c) 18 := by
    rintro ⟨vertices,distinct,edges⟩
    have found : MonochromaticCycle 18 colour := ⟨vertices,distinct,c,fun i=>(edges i).2⟩
    have target : 2*k=18 := by omega
    exact absence (target.symm ▸ found)
  have lower : base k<s := by
    apply Nat.lt_of_not_ge
    intro small
    by_cases exceptional : s=34
    · have bound := exceptional_actual (G c) xs nd (size.trans exceptional) no18 cap34
      rw [exceptional,profile.exceptional34] at above
      exact (not_lt_of_ge bound) above
    have bound := small_actual (by omega) colour sym c absence xs nd (by omega)
    exact (not_lt_of_ge (bound.trans (profile.small xs.length (by omega) (by omega))))
      (by simpa only [size] using above)
  have upper : s≤N := by
    have count := nd.length_le_of_subset (show xs⊆List.finRange N from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using count
  have regular : s≠35 := by
    intro exceptional
    have bound := exceptional_actual (G c) xs nd (size.trans exceptional) no18 cap35
    rw [exceptional,profile.exceptional35] at above
    exact (not_lt_of_ge bound) above
  have degree (x : Fin N) (hx : x∈xs) : profile.degree s≤(G c).degreeIn xs x := by
    have erase : (xs.erase x).length=s-1 := by rw [List.length_erase_of_mem hx,size]
    have old := proper (xs.erase x) (nd.erase x) (by omega)
    rw [erase] at old
    have step := profile.step s lower upper regular
    have count := (G c).edgeCountIn_erase hx
    omega
  let K : Core colour sym c profile :=
    ⟨xs,nd,by omega,by omega,by simpa only [size] using regular,no18,by simpa only [size] using above,by simpa only [size] using proper,
      by simpa only [size] using degree⟩
  refine ⟨c,K,?_⟩
  by_contra! noTriangle
  have positive : 0<k-2 := by omega
  have pathBudget : EvenTriangleCutBudget.EvenPathBudget.{0} (k-2) := by
    intro V _ _ H _ side split forbidden
    exact BipartiteGRSReduction.from_degree_steps positive
      (BipartiteJacksonConsumer.unbalanced_step positive BipartiteJacksonCovering.covering_cycles)
      (BipartiteBalancedGRSFinal.balanced_step (k-2)) H side split forbidden
  have bound := triangle_bound K.graph (by omega : 2≤k) pathBudget noTriangle
    (fun cycle=>absence (K.cycle_to_colour cycle))
  have exactEdges : K.graph.edgeFinset.card=(G c).edgeCountIn K.vertices := by
    calc
      _ = Nat.card K.graph.edgeSet := by rw [Nat.card_eq_fintype_card,card_edgeSet]
      _ = Nat.card ((InitialCoreConnectivity.actualGraph (G c)).induce {v | v∈K.vertices}).edgeSet := rfl
      _ = ((InitialCoreConnectivity.actualGraph (G c)).induce {v | v∈K.vertices}).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card,card_edgeSet]
      _ = _ := ActualFamilyEdgeCount.eq_edgeCountIn (G c) K.vertices K.distinct
  rw [ActualCoreComponents.family_order K.vertices K.distinct,exactEdges] at bound
  exact (not_lt_of_ge (bound.trans (profile.triangle K.vertices.length K.lower K.upper K.regular))) K.above

#print axioms Core.connected_after_deletion
#print axioms recruit

end Erdos556External.TeamC18Core

namespace Erdos556External.TeamC18CutAssembly
open RamseyC9 Even47Numerics TeamC18CutCheck
open TeamC18Core
set_option autoImplicit false

private theorem side_actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat → Nat} {s d : Nat}
    (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (rawRight : G.edgeCountIn B≤f B.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 18)
    (cert : Side f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  have minimum (x : Fin n) (hx : x∈A) : d≤G.degreeIn (A++S++B) x :=
    degree x (List.mem_append_left _ (List.mem_append_left _ hx))
  obtain ⟨form,witness⟩ := cert
  cases form with
  | «local» h =>
    obtain ⟨price,licensed⟩ := witness
    exact (TeamC18LocalPaid.engine G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using licensed) right avoid).trans price
  | spliced r inserts h =>
    obtain ⟨price,rawPrice,licensed⟩ := witness
    exact TeamC18SplicedPaid.bound G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using licensed)
      right rawRight price (by simpa only [List.length_append,Nat.add_sub_cancel_left] using rawPrice) avoid
theorem engine : CutEngine Paid := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  classical
  rcases certificate with old|first|second
  · exact TeamC18OldCut.actual G A S B once noCross degree left right avoid old
  · exact side_actual G A S B once noCross degree right rawB avoid first
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have otherRight : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have otherDegree (x : Fin n) (hx : x∈B++S++A) : d≤G.degreeIn (B++S++A) x := by
    have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
    rw [agree]
    exact degree x (swap.subset hx)
  have otherNoCross : ∀ x∈B,∀ y∈A,¬G.Adj x y :=
    fun x hx y hy e=>noCross y hy x hx (G.symmetric e)
  have moved : Side f s d S.length (B++S).length (S++A).length :=
    by simpa only [List.length_append,Nat.add_comm] using second
  have result := side_actual G B S A
    (swap.nodup_iff.mpr once) otherNoCross otherDegree otherRight rawA avoid moved
  rwa [G.edgeCountIn_perm swap] at result

#print axioms engine
end Erdos556External.TeamC18CutAssembly
