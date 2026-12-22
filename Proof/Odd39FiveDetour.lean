module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all Odd39OneOmissionFanOrders

/-! Christian Hissibini, private. The two overlapping windows of a
five-edge detour at surplus 16. The common neighbour of the middle
vertices reduces their combined contribution into the standard path. -/
namespace Erdos556External.Odd39FiveDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd39FiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem outside_detour_from_order {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (w : Exterior P Q apart) (tag : Fin 7→Option (Fin 6)) (injective : Function.Injective tag)
    (first : tag 0=some 0) (last : tag 6=some 5)
    (chain : ∀ i : Fin 6,G.Adj ((tag i.castSucc).elim w.val.val Q.vertex)
      ((tag i.succ).elim w.val.val Q.vertex)) : OutsideExtension P Q := by
  let label (r : Option (Fin 6)) := r.elim w.val.val Q.vertex
  have distinct : Function.Injective label := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (w.property j (Subtype.ext same.symm)).elim
    | some i =>
      cases b with
      | none => exact (w.property i (Subtype.ext same)).elim
      | some j => exact congrArg some (Q.injective same)
  let R : Path G.Adj (5+1+1) := ⟨label∘tag,distinct.comp injective,chain⟩
  refine ⟨1,by decide,by decide,R,congrArg label first,congrArg label last,?_⟩
  intro i j
  change P.vertex i≠label (tag j)
  cases tag j with
  | none => exact w.val.property i
  | some a => exact apart i a

private theorem close_almost_clique_fan {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (a b : Fin 6) (omissionOrder : a<b) (nonconsecutive : a.val+1≠b.val)
    (full : ∀ i j : Fin 6,i≠j → ¬((i=a ∧ j=b) ∨ (i=b ∧ j=a)) →
      G.Adj (Q.vertex i) (Q.vertex j))
    (u v : Fin 6) (ordered : u<v) (inside : u≠0 ∨ v≠5) (w : Exterior P Q apart)
    (first : G.Adj (Q.vertex u) w.val.val) (last : G.Adj (Q.vertex v) w.val.val) :
    OutsideExtension P Q := by
  obtain ⟨f,inj,head,tail,each⟩ := Odd39OneOmissionFanOrders.choose u v a b ordered inside omissionOrder nonconsecutive
  apply outside_detour_from_order G P Q apart w f inj head tail
  intro i
  have step := each i
  cases hx : f i.castSucc with
  | none =>
    cases hy : f i.succ with
    | none =>
      simp only [hx,hy,Odd39OneOmissionFanOrders.allowed] at step
    | some y =>
      have either : y=u ∨ y=v := by
        simpa only [hx,hy,Odd39OneOmissionFanOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first.symm) (fun eq=>eq.symm ▸ last.symm)
  | some x =>
    cases hy : f i.succ with
    | none =>
      have either : x=u ∨ x=v := by
        simpa only [hx,hy,Odd39OneOmissionFanOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first) (fun eq=>eq.symm ▸ last)
    | some y =>
      have info : x≠y ∧ ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a)) := by
        simpa only [hx,hy,Odd39OneOmissionFanOrders.allowed] using step
      exact full x y info.1 info.2

private theorem contact_missing_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (i j : Fin 6) (ne : i≠j) (absent : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)≤4 := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).filter (fun z=>G.Adj (Q.vertex i) (Q.vertex z))
  have subset : S⊆((Finset.univ : Finset (Fin 6)).erase i).erase j := by
    intro z hit
    have edge := (Finset.mem_filter.mp hit).2
    exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ edge),
      Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ edge),Finset.mem_univ _⟩⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at count
  have exactSize : S.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  omega

private theorem common_of_seven {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (large : 7≤contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3)) :
    ∃ z : Fin 6,G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z) := by
  classical
  by_contra missing
  let A := (Finset.univ : Finset (Fin 6)).filter (fun z=>G.Adj (Q.vertex 2) (Q.vertex z))
  let B := (Finset.univ : Finset (Fin 6)).filter (fun z=>G.Adj (Q.vertex 3) (Q.vertex z))
  have apart : Disjoint A B := Finset.disjoint_left.mpr (fun z za zb=>missing
    ⟨z,(Finset.mem_filter.mp za).2,(Finset.mem_filter.mp zb).2⟩)
  have total := Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint apart,Fintype.card_fin] at total
  have a : A.card=contacts Q (Q.vertex 2) := (Fintype.card_subtype _).symm
  have b : B.card=contacts Q (Q.vertex 3) := (Fintype.card_subtype _).symm
  omega

private theorem six_sum (u : Fin 6→Nat) :
    (∑ j : Fin 6,u j)=u 0+u 1+u 2+u 3+u 4+u 5 := by
  have stock : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 6)∉({1,2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6)∉({2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6)∉({3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6)∉({4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6)∉({5} : Finset (Fin 6))),Finset.sum_singleton]
  omega

private theorem almost_clique {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (dense : 28≤∑ j : Fin 6,contacts Q (Q.vertex j)) :
    ∃ a b : Fin 6, a<b ∧ a.val+1≠b.val ∧
      ∀ i j : Fin 6, i≠j → ¬((i=a ∧ j=b) ∨ (i=b ∧ j=a)) →
        G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_cases hasMissing : ∃ a b : Fin 6,a<b ∧ ¬G.Adj (Q.vertex a) (Q.vertex b)
  · obtain ⟨a,b,ordered,absent⟩ := hasMissing
    have ab : a≠b := ne_of_lt ordered
    have nonconsecutive : a.val+1≠b.val := by
      intro adjacent
      let k : Fin 5 := ⟨a.val,by have := b.isLt;omega⟩
      have ka : k.castSucc=a := Fin.ext rfl
      have kb : k.succ=b := Fin.ext adjacent
      exact absent (ka ▸ kb ▸ Q.step k)
    refine ⟨a,b,ordered,nonconsecutive,?_⟩
    let d (i : Fin 6) := 5-contacts Q (Q.vertex i)
    have da : 1≤d a := by
      have cut := contact_missing_bound G Q a b ab absent
      dsimp [d]
      omega
    have db : 1≤d b := by
      have cut := contact_missing_bound G Q b a ab.symm (fun edge=>absent edge.symm)
      dsimp [d]
      omega
    have gapSum : (∑ i : Fin 6,d i)≤2 := by
      rw [six_sum] at dense ⊢
      have cap (i : Fin 6) : contacts Q (Q.vertex i)≤5 :=
        contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
      have e0 := cap 0
      have e1 := cap 1
      have e2 := cap 2
      have e3 := cap 3
      have e4 := cap 4
      have e5 := cap 5
      dsimp [d]
      omega
    let rest := ((Finset.univ : Finset (Fin 6)).erase a).erase b
    have bInside : b∈(Finset.univ : Finset (Fin 6)).erase a :=
      Finset.mem_erase.mpr ⟨ab.symm,Finset.mem_univ _⟩
    have sumA := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ a)
    have sumB := Finset.sum_erase_add ((Finset.univ : Finset (Fin 6)).erase a) d bInside
    change (∑ x∈rest,d x)+d b=_ at sumB
    have restZero : (∑ x∈rest,d x)=0 := by omega
    have others {i j : Fin 6} (ia : i≠a) (ib : i≠b) (ij : i≠j) :
        G.Adj (Q.vertex i) (Q.vertex j) := by
      have iInside : i∈rest := Finset.mem_erase.mpr
        ⟨ib,Finset.mem_erase.mpr ⟨ia,Finset.mem_univ _⟩⟩
      have sumI := Finset.sum_erase_add rest d iInside
      by_contra missing
      have cut := contact_missing_bound G Q i j ij missing
      have di : 1≤d i := by dsimp [d];omega
      omega
    intro i j different notOmitted
    by_cases ia : i=a
    · subst i
      have jb : j≠b := fun eq=>notOmitted (.inl ⟨rfl,eq⟩)
      exact (others (Ne.symm different) jb (Ne.symm different)).symm
    by_cases ib : i=b
    · subst i
      have ja : j≠a := fun eq=>notOmitted (.inr ⟨rfl,eq⟩)
      exact (others ja (Ne.symm different) (Ne.symm different)).symm
    exact others ia ib different
  refine ⟨0,2,by decide,by decide,?_⟩
  intro i j ne _
  by_contra missing
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact hasMissing ⟨i,j,ij,missing⟩
  exact hasMissing ⟨j,i,ji,fun edge=>missing edge.symm⟩

set_option maxHeartbeats 2500000 in
private theorem recruit_window {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ) (long : 13≤p)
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
  by_cases left : Fintype.card Z+3<score 0 room0
  · exact ⟨0,room0,FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide) (disjoint 0 room0) left⟩
  by_cases right : Fintype.card Z+3<score 2 room2
  · exact ⟨2,room2,FourRowNonconsecutive.recruit (row 2 room2) 2 (by decide) (disjoint 2 room2) right⟩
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
  have lp : u 0+u 1+u 2+u 3≤p+4 := by
    let S := T.window (D:=3) ⟨0,by decide⟩
    exact (odd39FiveIncidence% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P S) (fun i j=>(S.vertex j).property i) standard
      (fun r=>(A 0 room0 r).val) id (fun _ _ e=>e) (fun _=>rfl)
  have vBound (i : Fin 6) : v i≤5 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have common : ∃ z : Fin 6,G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z) := by
    by_cases enough : 7≤v 2+v 3
    · exact common_of_seven G Q enough
    have firstFull : v 0=5 := by omega
    have fromFirst (i : Fin 6) (ne : (0 : Fin 6)≠i) : G.Adj (Q.vertex 0) (Q.vertex i) := by
      by_contra absent
      have small : v 0≤4 := contact_missing_bound G Q 0 i ne absent
      omega
    exact ⟨0,(fromFirst 2 (by decide)).symm,(fromFirst 3 (by decide)).symm⟩
  obtain ⟨z,first,last⟩ := common
  have middle : 2*(u 2+u 3)<p+6 := by
    apply Nat.lt_of_not_ge
    intro dense
    apply standard
    exact CommonNeighborExtension.extend_through_common (fun _ _ e=>e.symm)
      (fun _ e=>G.irrefl e) P (Q.vertex 2) (Q.vertex 3) (Q.vertex z)
      (fun e=>(by decide : (2 : Fin 6)≠3) (Q.injective e))
      (fun i=>apart i 2) (fun i=>apart i 3) (fun i=>apart i z) first last.symm dense
  have all := contacts_total G P Q apart standard
  change (∑ j : Fin 6,u j)≤p+6 at all
  rw [six_sum] at all
  have almostDense : 28≤(∑ j : Fin 6,v j) := by
    rw [six_sum]
    omega
  obtain ⟨missingA,missingB,missingOrder,missingGap,allPresent⟩ :=
    almost_clique G Q (show 28≤∑ j : Fin 6,contacts Q (Q.vertex j) from almostDense)
  have many : Fintype.card Z<score 0 room0 := by omega
  obtain ⟨fan⟩ := FourRowNonconsecutive.recruit (row 0 room0) 1 (by decide) (disjoint 0 room0)
    (show Fintype.card Z+3*(1-1)<score 0 room0 by omega)
  let a : Fin 6 := ⟨0+fan.first.val,by have := fan.first.isLt;omega⟩
  let b : Fin 6 := ⟨0+fan.last.val,by have := fan.last.isLt;omega⟩
  have ab : a<b := by change 0+fan.first.val<0+fan.last.val; have := fan.gap; omega
  have inWindow : a≠0 ∨ b≠5 := by
    right
    intro eq
    have value := congrArg Fin.val eq
    change 0+fan.last.val=5 at value
    have := fan.last.isLt
    omega
  exact (detour (close_almost_clique_fan G P Q apart missingA missingB missingOrder missingGap allPresent a b ab inWindow
    (fan.vertices 0) (fan.starts 0) (fan.ends 0))).elim

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ) (long : 13≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 5
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := recruit_window G minimum margin long P Q apart noStandard noDetour
    let A := firstRows T h room
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd39FiveIncidence% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+1 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+1
      omega
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    dsimp only [q] at budgetB qBoundB order lastCount
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd39FiveDetour
