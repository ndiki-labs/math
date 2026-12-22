module
import all C32Q3FanSchedule
import all CroppedUnorderedGapBudget

namespace Erdos556External.C22Q3FanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData
open Odd29ContactRoutes Odd29Q3Budget Odd29Q3ContactData C36ThreeFanData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def mixedEdges (mirror wing rim joined : Bool) : Edges :=
  [(0,1),(1,2),(2,3),(0,5),(3,5)] ++
    (if mirror then [(1,4),(3,4)] else [(0,4),(2,4)]) ++
    (if wing then (if mirror then [(1,3)] else [(0,2)]) else []) ++
    (if rim then [(0,3)] else []) ++ (if joined then [(4,5)] else [])

def Supports (E : Edges) (W : Cover 3) : Prop :=
  W.rows.Nodup ∧
  (W.rows.all (fun i=>W.carrier.contains i)=true) ∧
  Chain 0 W.carrier (link E) ∧
  (W.rows.all (fun i=>W.rows.all (fun j=>decide (i≠j →
    Odd35LocalRoute.Detour (q:=3) (some (0:Tag)) (some (3:Tag)) (W.openAt i j)
      (withOne E i j))))=true)

instance (E : Edges) (W : Cover 3) : Decidable (Supports E W) := by
  unfold Supports
  infer_instance

def Choice (E : Edges) : Prop :=
  (∃ order,Odd35LocalRoute.Detour (q:=3) 0 3 order (link E)) ∨
  ∃ W : Cover 3,Supports E W ∧
    ((W.rows.length=5 ∧ W.carrier.length≤6 ∧ charged E W≤25) ∨
      ∃ four : W.rows.length=4,C32Q3FanSchedule.PlanFor.{u} E W four)

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (one : 1≤surplus) (stock : 20≤δ+surplus) (long : 16≤p) (roof : p≤19)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (anchors : surplus≤2 → ∃ i j : Fin (p+1),i.val+8=j.val ∧
      G.Adj (Q.vertex 0) (P.vertex i) ∧ G.Adj (Q.vertex 3) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (E : Edges) (geometry : ∀ i j,link E i j ↔ G.Adj (labels b c i) (labels b c j))
    (result : Choice.{u} E) : False := by
  classical
  let q := 3
  let label := labels b c
  have knownEdges (i j : Tag) (hit : link E i j) : G.Adj (label i) (label j) := (geometry i j).1 hit
  have blocked (i j : Tag) (hit : G.Adj (label i) (label j)) : link E i j := (geometry i j).2 hit
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last := label_last b c
  rcases result with ⟨route,certified⟩|⟨W,shape,numerical⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last route (link E) certified knownEdges)
  obtain ⟨rowNodup,subset,walk,shares⟩ := shape
  let k := W.rows.length
  let row (i : Fin k) : Outside P := ⟨label (W.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective W.atRow := by
    intro a d eq
    apply Fin.ext
    exact rowNodup.eq_of_getElem_eq a.isLt d.isLt eq
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (z : Exterior P Q apart) (zb : z≠b) (zc : z≠c)
      (left : G.Adj (row i).val z.val.val) (right : G.Adj (row j).val z.val.val) : False := by
    let withZ (x : Option (Label q)) : V := x.elim z.val.val label
    have avoidsZ (x : Label q) : label x≠z.val.val := by
      refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ x
      · intro a different
        apply z.property a
        apply Subtype.ext
        change Q.vertex a=z.val.val
        simpa [label,labels] using different
      intro a same
      have physical : label (Fin.natAdd 4 a)=(extras b c a).val.val :=
        Fin.append_right _ _ _
      change label (Fin.natAdd 4 a)=z.val.val at same
      rw [physical] at same
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · exact zb (Subtype.ext (Subtype.ext (by simpa [extras] using same.symm)))
      exact zc (Subtype.ext (Subtype.ext (by simpa [extras] using same.symm)))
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
    have safe (a : Fin (p+1)) (x : Option (Label q)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact z.val.property a
      | some x => exact avoided a x
    have route := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shares _ (rowMem i)) _ (rowMem j))
      (fun hit=>differentRows (rowIdentity hit))
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some (Fin.ofNat _ q)) first last
      (W.openAt (W.atRow i) (W.atRow j)) (withOne E (W.atRow i) (W.atRow j)) route ?_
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
      have big : 0<W.rows.length := by rcases numerical with ⟨h,_⟩|⟨h,_⟩ <;> omega
      have t := inside ⟨0,big⟩
      obtain ⟨i, _⟩ := List.mem_iff_get.mp t
      exact Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 W.carrier
    (link E) walk knownEdges n size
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
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjointT standard embedding injective
  simp only [positions] at payP
  have charge := Odd35LocalAccounting.charge G minimum P Q apart row b c different shared
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card (Exterior P Q apart) at order
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // link E (W.atRow i) (Fin.castAdd 2 j)} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // link E (W.atRow i) (Fin.castAdd 2 j)} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤costQ E W at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤costExterior E W j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // link E (W.atRow i) (extTag q j)} :=
      ⟨i.val,blocked _ _ (by
        change G.Adj (row i.val).val (label (Fin.natAdd 4 j))
        have physical : label (Fin.natAdd 4 j)=(extras b c j).val.val :=
          Fin.append_right _ _ _
        rw [physical]
        exact i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have budget : k*δ+2≤(∑ i : Fin k,contacts P (row i).val)+charged E W+
      Fintype.card (Exterior P Q apart) := by
    unfold charged
    omega
  rcases numerical with ⟨five,small,limit⟩|⟨four,plan⟩
  · have full : k*δ=5*δ := by rw [show k=5 from five]
    have smallCarrier : n+1≤6 := by omega
    have dnom : (p+n+1)/(k+1)=(p+n+1)/6 := by rw [show k=5 from five]
    rw [dnom] at payP
    have score : (∑ i : Fin k,contacts P (row i).val)≤p+3 := by omega
    have extCap (x : Exterior P Q apart) : contacts Q x.val.val≤2 := by
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) x.val x.property
      change 2*contacts Q x.val.val≤5 at sparse
      omega
    have contactCap (i : Fin k) : contacts Q (row i).val≤3 := by
      by_cases onQ : ∃ j : Fin 4,Q.vertex j=(row i).val
      · obtain ⟨j,eq⟩ := onQ
        rw [←eq]
        exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
      let x : Exterior P Q apart := ⟨row i,fun j eq=>onQ ⟨j,congrArg Subtype.val eq⟩⟩
      exact (extCap x).trans (by decide)
    have tightQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>contactCap i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at tightQ
    have tagCap (j : Fin 2) :
        Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤3 := by
      let x := extras b c j
      let Selected := {i : Fin k // G.Adj (row i).val x.val.val}
      let CoreNeighbors := {a : Fin 4 // G.Adj x.val.val (Q.vertex a)}
      have physical : label (Fin.natAdd 4 j)=x.val.val := Fin.append_right _ _ _
      have off (i : Selected) : W.atRow i.val≠Fin.natAdd 4 j := by
        intro eq
        have e := i.property
        change G.Adj (label (W.atRow i.val)) x.val.val at e
        rw [eq,physical] at e
        exact G.irrefl e
      let project (i : Selected) : CoreNeighbors ⊕ Unit :=
        if h : (W.atRow i.val).val<4 then
          .inl ⟨⟨(W.atRow i.val).val,h⟩,by
            have eq : Fin.castAdd 2 (⟨(W.atRow i.val).val,h⟩ : Fin 4)=W.atRow i.val :=
              Fin.ext rfl
            have adj := i.property
            change G.Adj (label (W.atRow i.val)) x.val.val at adj
            rw [←eq] at adj
            simpa only [label,labels,Fin.append_left] using adj.symm⟩
        else .inr ()
      have projectInj : Function.Injective project := by
        intro i l equal
        have equalTag : W.atRow i.val=W.atRow l.val := by
          by_cases hi : (W.atRow i.val).val<4 <;> by_cases hl : (W.atRow l.val).val<4
          · simp only [project,dif_pos hi,dif_pos hl,Sum.inl.injEq] at equal
            exact Fin.ext (congrArg (fun a : CoreNeighbors=>a.val.val) equal)
          · simp [project,hi,hl] at equal
          · simp [project,hi,hl] at equal
          have o := off i
          have oo := off l
          have valueOff (a : Fin 6) (ne : a≠Fin.natAdd 4 j) : a.val≠4+j.val := by
            intro eq
            exact ne (Fin.ext eq)
          have oi := valueOff _ o
          have ol := valueOff _ oo
          exact Fin.ext (by omega)
        exact Subtype.ext (rowIdentity equalTag)
      have bound := Fintype.card_le_of_injective project projectInj
      rw [Fintype.card_sum,Fintype.card_unit] at bound
      change Fintype.card Selected≤contacts Q x.val.val+1 at bound
      exact bound.trans (by have h := extCap x; omega)
    have baseB := tagCap 0
    have baseC := tagCap 1
    change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤3 at baseB
    change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤3 at baseC
    omega
  have full : k*δ=4*δ := by rw [show k=4 from four]
  have paid := plan G P label once avoided standard knownEdges long (by omega) one (fun tight=>by
    obtain ⟨i,j,gap,inI,inJ⟩ := anchors tight
    refine ⟨i,j,gap,?_,?_⟩
    · change G.Adj (Q.vertex 0) (P.vertex i)
      exact inI
    change G.Adj (Q.vertex 3) (P.vertex j)
    exact inJ)
  change (∑ i : Fin k,contacts P (row i).val)+charged E W≤p+6+surplus at paid
  omega

#print axioms exclude
end Erdos556External.C22Q3FanExecute
