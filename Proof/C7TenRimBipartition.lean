module
import all C7TenRimSplices
import Mathlib.Data.Fin.VecNotation

/-! A bipartition of the ten-rim extends across the three outside
vertices in a two-connected graph. The contact constraints apply on the
actual vertices, including exterior rows without any contact. -/
namespace Erdos556External.C7TenRimBipartition

open RamseyC9 ExteriorBlockReduction C7ThirteenTenExterior C7TenRimSplices
open C7TenRimPorts (ParityCut)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem position (v : Fin 13) : (∃ a,inside a=v) ∨ ∃ u,outside u=v := by revert v;decide +kernel

private theorem extremities : ∀ x y : Fin 3,x≠y → ∃ z : Fin 3,z≠x ∧ z≠y :=
  by decide +kernel

private theorem choose_rim : ∀ removed : Fin 13,∃ a : Fin 10,inside a≠removed :=
  by decide +kernel

private theorem no_cut (G : Graph 13) (two : G.IsTwoConnected)
    (removed : Fin 13) (D : Finset (Fin 3)) (present : D.Nonempty)
    (insideD : ∀ u∈D,outside u≠removed)
    (closedOut : ∀ u∈D,∀ v∉D,G.Adj (outside u) (outside v) → outside v=removed)
    (closedRim : ∀ u∈D,∀ a∈contacts G u,inside a=removed) : False := by
  obtain ⟨u,hu⟩ := present
  obtain ⟨a,ha⟩ := choose_rim removed
  obtain ⟨k,P,free⟩ := two.2 removed (outside u) (inside a) (insideD u hu) ha
  have along (i : Fin (k+1)) : ∃ v∈D,outside v=P.vertex i := by
    induction i using Fin.induction with
    | zero => exact ⟨u,hu,P.first.symm⟩
    | succ i ih =>
      obtain ⟨v,hv,hvAt⟩ := ih
      have step := P.consecutive i
      rcases position (P.vertex i.succ) with ⟨a',endAt⟩|⟨w,endAt⟩
      · have spoke : a'∈contacts G v :=
          (attach G _ _).mpr (G.symmetric (hvAt.symm ▸ endAt.symm ▸ step))
        exact (free i.succ (endAt.symm.trans (closedRim v hv a' spoke))).elim
      by_cases hw : w∈D
      · exact ⟨w,hw,endAt⟩
      have edge : G.Adj (outside v) (outside w) := hvAt.symm ▸ endAt.symm ▸ step
      exact (free i.succ (endAt.symm.trans (closedOut v hv w hw edge))).elim
  obtain ⟨v,_,hv⟩ := along (Fin.last k)
  exact inside_outside a v ((hv.trans P.last).symm)

private theorem two_rows (G : Graph 13) (two : G.IsTwoConnected) :
    ∃ x y : Fin 3,x≠y ∧ (contacts G x).Nonempty ∧ (contacts G y).Nonempty := by
  classical
  by_contra! missing
  let x : Fin 3 := if h : ∃ x : Fin 3,(contacts G x).Nonempty then Classical.choose h else 0
  have empty (y : Fin 3) (other : y≠x) : ¬(contacts G y).Nonempty := by
    intro hy
    have available : ∃ x : Fin 3,(contacts G x).Nonempty := ⟨y,hy⟩
    have hx : (contacts G x).Nonempty := by simpa [x,available] using Classical.choose_spec available
    rw [missing x y other.symm hx] at hy
    exact Finset.not_nonempty_empty hy
  let D : Finset (Fin 3) := Finset.univ.erase x
  have present : D.Nonempty := by
    obtain ⟨y,hy⟩ := (by decide +kernel : ∀ x : Fin 3,∃ y : Fin 3,y≠x) x
    exact ⟨y,Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩⟩
  apply no_cut G two (outside x) D present
  · intro u hu eq
    exact (Finset.mem_erase.mp hu).1 (outside_injective eq)
  · intro _ _ v hv _
    have same : v=x := by simpa [D] using hv
    rw [same]
  intro u hu a ha
  exact (empty u (Finset.mem_erase.mp hu).1 ⟨a,ha⟩).elim

private theorem edge_different (G : Graph 13) (two : G.IsTwoConnected) (cut : ParityCut (clip G))
    (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) (long : ¬G.HasCycleAtLeast 11)
    (dense : 34≤G.edgeCount) (absent : ¬ContainsExact G 7)
    {x y : Fin 3} (xy : G.Adj (outside x) (outside y))
    {a b : Fin 10} (ha : a∈contacts G x) (hb : b∈contacts G y) :
    a.val%2≠b.val%2 := by
  classical
  intro equalParity
  have floor := core_floor G ham long dense
  have same := collapse_edge G cut ham floor absent xy ha hb equalParity
  subst b
  have first (k : Fin 10) (hk : k∈contacts G x) : k=a :=
    collapse_edge G cut ham floor absent xy hk hb (row_parity G cut ham floor absent hk ha)
  have second (k : Fin 10) (hk : k∈contacts G y) : k=a :=
    collapse_edge G cut ham floor absent (G.symmetric xy) hk ha
      (row_parity G cut ham floor absent hk hb)
  have different : x≠y := fun eq=>G.loopless _ (eq ▸ xy)
  obtain ⟨z,zx,zy⟩ := extremities x y different
  have names : ∀ u : Fin 3,u=x ∨ u=y ∨ u=z := by
    exact (by decide +kernel : ∀ x y z : Fin 3,x≠y → z≠x → z≠y →
      ∀ u : Fin 3,u=x ∨ u=y ∨ u=z) x y z different zx zy
  have lemma_all (third : ∀ k∈contacts G z,k=a) : False := by
    apply no_cut G two (inside a) Finset.univ ⟨x,Finset.mem_univ _⟩
    · exact fun u _=>(inside_outside a u).symm
    · intro _ _ u hu _
      exact (hu (Finset.mem_univ u)).elim
    intro u _ i hi
    rcases names u with rfl|rfl|rfl
    · rw [first i hi]
    · rw [second i hi]
    rw [third i hi]
  by_cases xz : G.Adj (outside x) (outside z)
  · apply lemma_all
    intro i hi
    have more := core_floor_along_two G ham long dense different.symm zy.symm zx.symm (G.symmetric xy) xz
    have agree := parity_along_two G cut ham more absent zy.symm (G.symmetric xy) xz hb hi
    exact collapse_edge G cut ham floor absent (G.symmetric xz) hi ha agree.symm
  by_cases yz : G.Adj (outside y) (outside z)
  · apply lemma_all
    intro i hi
    have more := core_floor_along_two G ham long dense different zx.symm zy.symm xy yz
    have agree := parity_along_two G cut ham more absent zx.symm xy yz ha hi
    exact collapse_edge G cut ham floor absent (G.symmetric yz) hi hb agree.symm
  apply no_cut G two (inside a) ({x,y} : Finset (Fin 3)) ⟨x,by simp⟩
  · exact fun u _=>(inside_outside a u).symm
  · intro u hu v hv edge
    have atV : v=z := by
      rcases names v with rfl|rfl|h
      · exact (hv (by simp)).elim
      · exact (hv (by simp)).elim
      exact h
    subst v
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact (xz edge).elim
    have eq := Finset.mem_singleton.mp h
    subst u
    exact (yz edge).elim
  intro u hu i hi
  rcases Finset.mem_insert.mp hu with rfl|h
  · rw [first i hi]
  have eq := Finset.mem_singleton.mp h
  subst u
  rw [second i hi]

private def allows (label : Option Bool) (b : Bool) : Prop := ∀ a, label=some a → b=a
private instance (label : Option Bool) (b : Bool) : Decidable (allows label b) := by unfold allows;infer_instance

private def agrees (left right : Option Bool) (flip : Bool) : Prop :=
  ∀ a b : Bool,left=some a → right=some b → if flip then a≠b else a=b

private instance (left right : Option Bool) (flip : Bool) : Decidable (agrees left right flip) := by
  unfold agrees
  infer_instance

private def decode (i : Fin 3) : Option Bool := if i=0 then none else some (i=2)
private def encode (x : Option Bool) : Fin 3 := match x with
  | none => 0
  | some false => 1
  | some true => 2
private theorem decodes (x : Option Bool) : decode (encode x)=x := by
  cases x with
  | none => decide
  | some x => cases x <;> decide

private abbrev BitTriple := Bool × Bool × Bool
private abbrev TagTriple := Fin 3 × Fin 3 × Fin 3

private def bits : List BitTriple :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private def tags : List TagTriple :=
  (List.finRange 3).flatMap fun x=>(List.finRange 3).flatMap fun y=>
    (List.finRange 3).map fun z=>(x,y,z)

private def admissible (e : BitTriple) (v : TagTriple) : Prop :=
  let (e01,e02,e12) := e
  let t0 := decode v.1
  let t1 := decode v.2.1
  let t2 := decode v.2.2
  ¬(e01=true ∧ e02=true ∧ e12=true) ∧
    (e01=true → agrees t0 t1 true) ∧ (e02=true → agrees t0 t2 true) ∧ (e12=true → agrees t1 t2 true) ∧
    (e02=true → e12=true → agrees t0 t1 false) ∧
    (e01=true → e12=true → agrees t0 t2 false) ∧
    (e01=true → e02=true → agrees t1 t2 false)

private instance (e : BitTriple) (v : TagTriple) : Decidable (admissible e v) := by
  rcases e with ⟨a,b,c⟩
  unfold admissible
  dsimp
  infer_instance

private def fills (e : BitTriple) (v : TagTriple) (p : BitTriple) : Prop :=
  allows (decode v.1) p.1 ∧ allows (decode v.2.1) p.2.1 ∧ allows (decode v.2.2) p.2.2 ∧
    (e.1=true → p.1≠p.2.1) ∧ (e.2.1=true → p.1≠p.2.2) ∧ (e.2.2=true → p.2.1≠p.2.2)

private instance (e : BitTriple) (v : TagTriple) (p : BitTriple) : Decidable (fills e v p) := by
  unfold fills
  infer_instance

private theorem table_checked : bits.all (fun e=>tags.all (fun t=>
    !decide (admissible e t) || bits.any (fun p=>decide (fills e t p))))=true := by decide +kernel

private theorem colour_table (e01 e02 e12 : Bool) (t0 t1 t2 : Option Bool) :
    ¬(e01=true ∧ e02=true ∧ e12=true) →
    (e01=true → agrees t0 t1 true) → (e02=true → agrees t0 t2 true) → (e12=true → agrees t1 t2 true) →
    (e02=true → e12=true → agrees t0 t1 false) →
    (e01=true → e12=true → agrees t0 t2 false) →
    (e01=true → e02=true → agrees t1 t2 false) →
    ∃ p0 p1 p2 : Bool,allows t0 p0 ∧ allows t1 p1 ∧ allows t2 p2 ∧
      (e01=true → p0≠p1) ∧ (e02=true → p0≠p2) ∧ (e12=true → p1≠p2) := by
  intro a b c d f g h
  let e : BitTriple := (e01,e02,e12)
  let v : TagTriple := (encode t0,encode t1,encode t2)
  have seen : e∈bits := by
    unfold e bits
    cases e01 <;> cases e02 <;> cases e12 <;> decide
  have listed : v∈tags := by
    apply List.mem_flatMap.mpr
    refine ⟨encode t0,List.mem_finRange _,List.mem_flatMap.mpr ?_⟩
    exact ⟨encode t1,List.mem_finRange _,List.mem_map.mpr ⟨encode t2,List.mem_finRange _,rfl⟩⟩
  have accepted : admissible e v := by
    simpa only [admissible,e,v,decodes] using And.intro a ⟨b,c,d,f,g,h⟩
  have all := List.all_eq_true.mp (List.all_eq_true.mp table_checked e seen) v listed
  simp only [decide_eq_true accepted,Bool.not_true,Bool.false_or] at all
  obtain ⟨p,_,path⟩ := List.any_eq_true.mp all
  have yes := of_decide_eq_true path
  exact ⟨p.1,p.2.1,p.2.2,by simpa only [fills,e,v,decodes] using yes⟩

private def rimTag (a : Fin 10) : Bool := a.val%2==0

private theorem sameTag (a b : Fin 10) : rimTag a=rimTag b ↔ a.val%2=b.val%2 := by revert a b;decide +kernel

theorem extend_bipartition (G : Graph 13) (two : G.IsTwoConnected) (cut : ParityCut (clip G))
    (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) (long : ¬G.HasCycleAtLeast 11)
    (dense : 34≤G.edgeCount) (absent : ¬ContainsExact G 7) : G.Bipartite := by
  classical
  let E (x y : Fin 3) := G.Adj (outside x) (outside y)
  let tag (u : Fin 3) : Option Bool :=
    if h : (contacts G u).Nonempty then some (!rimTag (Classical.choose h)) else none
  have floor := core_floor G ham long dense
  have edge (x y : Fin 3) (link : E x y) {i j : Fin 10}
      (hi : i∈contacts G x) (hj : j∈contacts G y) : i.val%2≠j.val%2 :=
    edge_different G two cut ham long dense absent link hi hj
  have wedge (x y z : Fin 3) (xy : x≠y) (xz : x≠z) (yz : y≠z)
      (link : E x y) (rest : E y z) {i j : Fin 10}
      (hi : i∈contacts G x) (hj : j∈contacts G z) : i.val%2=j.val%2 :=
    parity_along_two G cut ham (core_floor_along_two G ham long dense xy xz yz link rest)
      absent xz link rest hi hj
  have noTriangle : ¬(E 0 1 ∧ E 0 2 ∧ E 1 2) := by
    rintro ⟨e01,e02,e12⟩
    have complete : ∀ x y : Fin 3,x≠y→E x y := by
      intro x y h
      fin_cases x <;> fin_cases y <;> first
      | exact (h rfl).elim
      | exact e01
      | exact e02
      | exact e12
      | exact G.symmetric e01
      | exact G.symmetric e02
      | exact G.symmetric e12
    obtain ⟨x,y,xy,⟨a,ha⟩,⟨b,hb⟩⟩ := two_rows G two
    obtain ⟨z,zx,zy⟩ := extremities x y xy
    exact edge x y (complete x y xy) ha hb
      (wedge x z y zx.symm xy zy (complete x z zx.symm) (complete z y zy) ha hb)
  have tag_of (u : Fin 3) {c : Bool} (eq : tag u=some c) : ∃ a∈contacts G u,c= !rimTag a := by
    unfold tag at eq
    split at eq
    · rename_i h
      exact ⟨Classical.choose h,Classical.choose_spec h,(Option.some.inj eq).symm⟩
    simp at eq
  have fixedTag (u : Fin 3) (a : Fin 10) (ha : a∈contacts G u) : tag u=some (!rimTag a) := by
    have nonempty : (contacts G u).Nonempty := ⟨a,ha⟩
    unfold tag
    rw [dite_eq_left nonempty]
    rw [(sameTag _ _).mpr (row_parity G cut ham floor absent (Classical.choose_spec nonempty) ha)]
  have tagAdjacent (x y : Fin 3) (link : E x y) : agrees (tag x) (tag y) true := by
    intro a b atX atY
    obtain ⟨i,hi,ei⟩ := tag_of x atX
    obtain ⟨j,hj,ej⟩ := tag_of y atY
    intro eq
    have h : (!rimTag i)=(!rimTag j) := ei.symm.trans (eq.trans ej)
    exact edge x y link hi hj ((sameTag _ _).mp ((by decide +kernel : ∀ a b : Bool,(!a)=(!b) → a=b) _ _ h))
  have tagWedge (x y z : Fin 3) (xy : x≠y) (xz : x≠z) (yz : y≠z)
      (link : E x y) (rest : E y z) : agrees (tag x) (tag z) false := by
    intro a b atX atZ
    obtain ⟨i,hi,ei⟩ := tag_of x atX
    obtain ⟨j,hj,ej⟩ := tag_of z atZ
    exact ei.trans (ej ▸ congrArg Bool.not ((sameTag _ _).mpr (wedge x y z xy xz yz link rest hi hj)))
  obtain ⟨p0,p1,p2,h0,h1,h2,p01,p02,p12⟩ := colour_table
    (decide (E 0 1)) (decide (E 0 2)) (decide (E 1 2)) (tag 0) (tag 1) (tag 2)
    (fun ⟨a,b,c⟩=>noTriangle ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c⟩)
    (fun h=>tagAdjacent 0 1 (of_decide_eq_true h))
    (fun h=>tagAdjacent 0 2 (of_decide_eq_true h))
    (fun h=>tagAdjacent 1 2 (of_decide_eq_true h))
    (fun a b=>tagWedge 0 2 1 (by decide) (by decide) (by decide)
      (of_decide_eq_true a) (G.symmetric (of_decide_eq_true b)))
    (fun a b=>tagWedge 0 1 2 (by decide) (by decide) (by decide)
      (of_decide_eq_true a) (of_decide_eq_true b))
    (fun a b=>tagWedge 1 0 2 (by decide) (by decide) (by decide)
      (G.symmetric (of_decide_eq_true a)) (of_decide_eq_true b))
  let p : Fin 3→Bool := ![p0,p1,p2]
  have consistent (u : Fin 3) : allows (tag u) (p u) := by
    fin_cases u <;> assumption
  have properOutside (x y : Fin 3) (h : E x y) : p x≠p y := by
    fin_cases x <;> fin_cases y <;>
      first
      | exact (G.loopless _ h).elim
      | exact p01 (decide_eq_true h)
      | exact p02 (decide_eq_true h)
      | exact p12 (decide_eq_true h)
      | exact Ne.symm (p01 (decide_eq_true (G.symmetric h)))
      | exact Ne.symm (p02 (decide_eq_true (G.symmetric h)))
      | exact Ne.symm (p12 (decide_eq_true (G.symmetric h)))
  let colour (x : Fin 13) := if h : x.val<10 then rimTag ⟨x.val,h⟩ else
    p ⟨x.val-10,by have := x.isLt;omega⟩
  have onRim (a : Fin 10) : colour (inside a)=rimTag a := by
    have yes : (inside a).val<10 := a.isLt
    unfold colour
    rw [dite_eq_left yes]
    rfl
  have onOutside (u : Fin 3) : colour (outside u)=p u := by
    have no : ¬(outside u).val<10 := by change ¬10+u.val<10;omega
    unfold colour
    rw [dite_eq_right no]
    congr
    change 10+u.val-10=u.val
    omega
  have spoke (a : Fin 10) (u : Fin 3) (h : G.Adj (inside a) (outside u)) : rimTag a≠p u := by
    have equal := consistent u _ (fixedTag u a ((attach G u a).mpr h))
    rw [equal]
    cases rimTag a <;> decide
  refine ⟨colour,?_⟩
  intro x y related
  rcases position x with ⟨a,rfl⟩|⟨u,rfl⟩ <;> rcases position y with ⟨b,rfl⟩|⟨v,rfl⟩
  · rw [onRim,onRim]
    exact fun h=>cut a b related ((sameTag _ _).mp h)
  · rw [onRim,onOutside]
    exact spoke _ _ related
  · rw [onOutside,onRim]
    exact (spoke _ _ (G.symmetric related)).symm
  rw [onOutside,onOutside]
  exact properOutside _ _ related

#print axioms extend_bipartition
end Erdos556External.C7TenRimBipartition
