module
import all C7EightRimContacts

/-! In a dense bipartite eight-rim each outside vertex has all contacts
on one side. With no edges in the exterior, the bipartition extends. -/
namespace Erdos556External.C7EightRimBipartite

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7EightRimContacts
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def OppositeShore (e : Edge 8) : Prop := e.1.val % 2 ≠ e.2.val % 2
instance (e : Edge 8) : Decidable (OppositeShore e) := by unfold OppositeShore; infer_instance

def ParityCut (H : Graph 8) : Prop := ∀ x y,H.Adj x y → OppositeShore (x,y)

theorem parity_cut {H : Graph 8} (proper : H.Bipartite)
    (edges : ∀ i,H.Adj i (cycleStep i 1)) : ParityCut H := by
  obtain ⟨p,good⟩ := proper
  have flip (i : Fin 8) : p (cycleStep i 1)= !(p i) := by
    have ne := good i (cycleStep i 1) (edges i)
    generalize p i=z at *
    generalize p (cycleStep i 1)=y at *
    cases z <;> cases y <;> simp_all
  have keyed : ∀ (j : Nat) (fit : j<8),
      p ⟨j,fit⟩=if j%2=0 then p 0 else !(p 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro fit
      let i : Fin 8 := ⟨j,by omega⟩
      have exact : cycleStep i 1=⟨j+1,fit⟩ := Fin.ext (Nat.mod_eq_of_lt fit)
      have march := flip i
      rw [exact,ih] at march
      by_cases h : j%2=0
      · have next : (j+1)%2≠0 := by omega
        simpa [h,next] using march
      have next : (j+1)%2=0 := by omega
      simpa [h,next] using march
  intro x y e
  have ne := good x y e
  have sameX := keyed x.val x.isLt
  have sameY := keyed y.val y.isLt
  change p x=_ at sameX
  change p y=_ at sameY
  intro same
  rw [sameX,sameY,show x.val%2=y.val%2 from same] at ne
  exact ne rfl

private def cut : Finset (Edge 8) := (edgePairs 8).toFinset.filter OppositeShore

private theorem cut_card : cut.card=16 := by decide +kernel

private noncomputable def missing_edges (H : Graph 8) : Finset (Edge 8) := by
  classical
  exact cut.filter fun e=>¬EdgePresent H e

private theorem deficit (H : Graph 8) (cross : ParityCut H) :
    (missing_edges H).card+H.edgeCount=16 := by
  classical
  let L := (edgePairs 8).filter (fun p=>decide (EdgePresent H p))
  have noDup : L.Nodup := List.filter_sublist.nodup (by decide +kernel)
  have count : H.edgeCount=L.toFinset.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter,List.toFinset_card_of_nodup noDup]
    rfl
  have eq : L.toFinset=cut.filter (EdgePresent H) := by
    ext e
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_filter,cut]
    constructor
    · rintro ⟨h,eH⟩
      exact ⟨⟨h,cross e.1 e.2 eH⟩,eH⟩
    exact fun ⟨⟨h,_⟩,eH⟩=>⟨h,eH⟩
  rw [count,eq,Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (EdgePresent H)).trans cut_card


private def extra (i : Fin 3) : Edge 8 :=
  if i=0 then (1,4) else if i=1 then (3,6) else (0,5)

private def word (i : Fin 3) : Word 8 :=
  if i=0 then [0,7,6,5,4,1] else if i=1 then [0,7,6,3,2,1] else [0,5,4,3,2,1]

private def label (L : Word 8) (i : Fin 6) : Fin 8 := L.getD i.val 0

private def Good (L : Word 8) (target : Fin 8) (allowed : List (Edge 8)) : Prop :=
  label L 0=0 ∧ label L 5=target ∧ Function.Injective (label L) ∧
    ∀ i : Fin 5,canon (label L i.castSucc) (label L i.succ)∈allowed

private instance (L : Word 8) (target : Fin 8) (allowed : List (Edge 8)) :
    Decidable (Good L target allowed) := by unfold Good Function.Injective;infer_instance

private theorem good : ∀ i : Fin 3,Good (word i) 1 (extra i::rim) := by decide +kernel

private theorem reversed_rim : Good [0,7,6,5,4,3] 3 rim := by decide +kernel

private theorem each_extra : ∀ i,extra i∈edgePairs 8 ∧ OppositeShore (extra i) := by decide +kernel

private theorem distinct_extra : Function.Injective extra := by decide +kernel

private theorem adjacent_of_canon (H : Graph 8) {x y : Fin 8} (h : EdgePresent H (canon x y)) :
    H.Adj x y := by
  unfold canon EdgePresent at h
  split at h
  · exact h
  exact H.symmetric h

private theorem route (H : Graph 8) {L : Word 8} {target : Fin 8} {allowed : List (Edge 8)}
    (checked : Good L target allowed) (supplied : ∀ p∈allowed,EdgePresent H p) :
    Nonempty (H.SimplePath 5 0 target) := by
  obtain ⟨first,last,unique,steps⟩ := checked
  exact ⟨⟨label L,unique,first,last,fun i=>adjacent_of_canon H (supplied _ (steps i))⟩⟩

private theorem shifted (H : Graph 8) (cut : ParityCut H)
    (ham : ∀ i,H.Adj i (cycleStep i 1)) (dense : 14≤H.edgeCount)
    (a : Fin 8) (d : Fin 8) (casesD : d=1 ∨ d=3) : Nonempty (H.SimplePath 5 a (cycleStep a d.val)) := by
  classical
  let f (i : Fin 8) := cycleStep a i.val
  have one : Function.Injective f :=
    (by decide +kernel : ∀ a : Fin 8,Function.Injective (fun i : Fin 8=>cycleStep a i.val)) a
  let J := H.induced f
  have sameCount := (smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) H f one
  have newHam (i : Fin 8) : J.Adj i (cycleStep i 1) := by
    change H.Adj (cycleStep a i.val) (cycleStep a (cycleStep i 1).val)
    rw [show ∀ x i : Fin 8,cycleStep x (cycleStep i 1).val=cycleStep (cycleStep x i.val) 1 from by decide +kernel]
    exact ham _
  have goodParity : ParityCut J := by
    intro i j edge same
    have shift : ∀ x i j : Fin 8,i.val%2=j.val%2 →
        (cycleStep x i.val).val%2=(cycleStep x j.val).val%2 := by decide +kernel
    exact cut _ _ edge (shift a i j same)
  have P : Nonempty (J.SimplePath 5 0 d) := by
    rcases casesD with rfl|rfl
    · have some : ∃ i : Fin 3,EdgePresent J (extra i) := by
        by_contra! missing
        let D := missing_edges J
        have paid (i : Fin 3) : extra i∈D := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (each_extra i).1,(each_extra i).2⟩,missing i⟩
        let e (i : Fin 3) : D := ⟨extra i,paid i⟩
        have unique : Function.Injective e := fun _ _ h=>distinct_extra (congrArg Subtype.val h)
        have owed := Fintype.card_le_of_injective e unique
        rw [Fintype.card_fin,Fintype.card_coe] at owed
        have bill : D.card+J.edgeCount=16 := deficit J goodParity
        change J.edgeCount=H.edgeCount at sameCount
        omega
      obtain ⟨i,proof⟩ := some
      apply route J (good i)
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact proof
      exact rim_present J newHam _ h
    exact route J reversed_rim (rim_present J newHam)
  obtain ⟨Q⟩ := P
  refine ⟨⟨f∘Q.vertex,one.comp Q.injective,?_,?_,Q.consecutive⟩⟩
  · change cycleStep a (Q.vertex 0).val=a
    have eq : Q.vertex 0=(0 : Fin 8) := Q.first
    rw [eq]
    exact (by decide +kernel : ∀ a : Fin 8,cycleStep a 0=a) a
  change cycleStep a (Q.vertex (Fin.last 5)).val=cycleStep a d.val
  rw [Q.last]

private theorem orientation : ∀ a b : Fin 8,a.val%2≠b.val%2 →
    ∃ z : Fin 8,∃ d∈([1,3] : List (Fin 8)),
    (a=z∧b=cycleStep z d.val) ∨ (b=z∧a=cycleStep z d.val) := by decide +kernel

private theorem five_between (H : Graph 8) (cut : ParityCut H)
    (ham : ∀ i,H.Adj i (cycleStep i 1)) (dense : 14≤H.edgeCount)
    {a b : Fin 8} (mixed : a.val%2≠b.val%2) : Nonempty (H.SimplePath 5 a b) := by
  obtain ⟨z,d,hd,turn⟩ := orientation a b mixed
  have choices : d=1∨d=3 := by simpa using hd
  have found := shifted H cut ham dense z d choices
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact found
  exact found.elim (fun P=>⟨P.reverse⟩)

private theorem same_parity (G : Graph 13) (cut : ParityCut (core G))
    (ham : ∀ i,(core G).Adj i (cycleStep i 1)) (dense : 14≤(core G).edgeCount)
    (absent : ¬ContainsExact G 7) {u : Fin 5} {a b : Fin 8}
    (ha : a∈contacts G u) (hb : b∈contacts G u) : a.val%2=b.val%2 := by
  by_contra mixed
  obtain ⟨P⟩ := five_between (core G) cut ham dense mixed
  let Q : G.SimplePath 5 (inside a) (inside b) :=
    ⟨inside∘P.vertex,(Fin.castLEEmb (by decide : 8≤13)).injective.comp P.injective,
      congrArg inside P.first,congrArg inside P.last,P.consecutive⟩
  let R := Q.snoc (outside u) (fun i=>inside_outside (P.vertex i) u) ((attach G u b).mp hb)
  exact absent ⟨R.vertex,R.injective,G.cycle_embedding_of_closed_path R (G.symmetric ((attach G u a).mp ha))⟩

private def rimTag (a : Fin 8) : Bool := a.val%2==0
private theorem tags (a b : Fin 8) : rimTag a=rimTag b ↔ a.val%2=b.val%2 := by revert a b;decide +kernel

theorem extends_independent (G : Graph 13) (bip : (core G).Bipartite)
    (ham : ∀ i,(core G).Adj i (cycleStep i 1)) (dense : 14≤(core G).edgeCount)
    (absent : ¬ContainsExact G 7) (none : ∀ u v,¬(exterior G).Adj u v) : G.Bipartite := by
  classical
  have cut := parity_cut bip ham
  let p (u : Fin 5) := if h : (contacts G u).Nonempty then !rimTag (Classical.choose h) else false
  let colour (x : Fin 13) := if h : x.val<8 then rimTag ⟨x.val,h⟩ else
    p ⟨x.val-8,by have := x.isLt;omega⟩
  have positions : ∀ x : Fin 13,(∃ a,inside a=x) ∨ ∃ u,outside u=x := by decide +kernel
  have onRim (a : Fin 8) : colour (inside a)=rimTag a := by
    have yes : (inside a).val<8 := a.isLt
    unfold colour
    rw [dite_eq_left yes]
    rfl
  have onOutside (u : Fin 5) : colour (outside u)=p u := by
    have no : ¬(outside u).val<8 := by change ¬8+u.val<8;omega
    unfold colour
    rw [dite_eq_right no]
    congr
    change 8+u.val-8=u.val
    omega
  have across (a : Fin 8) (u : Fin 5) (edge : G.Adj (inside a) (outside u)) :
      rimTag a≠p u := by
    have ha : a∈contacts G u := (attach G u a).mpr edge
    have some : (contacts G u).Nonempty := ⟨a,ha⟩
    have parity := same_parity G cut ham dense absent ha (Classical.choose_spec some)
    unfold p
    rw [dite_eq_left some,←(tags _ _).mpr parity]
    cases rimTag a <;> decide
  refine ⟨colour,?_⟩
  intro x y edge
  rcases positions x with ⟨a,rfl⟩|⟨u,rfl⟩ <;> rcases positions y with ⟨b,rfl⟩|⟨v,rfl⟩
  · rw [onRim,onRim]
    exact fun equal=>cut a b edge ((tags _ _).mp equal)
  · rw [onRim,onOutside]
    exact across a v edge
  · rw [onOutside,onRim]
    exact (across b u (G.symmetric edge)).symm
  exact (none _ _ edge).elim

#print axioms extends_independent
end Erdos556External.C7EightRimBipartite
