module
import all C32Q3BareKeep
namespace Erdos556External.C18CliqueKeep
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def gap (i j : Nat) := i-j+(j-i)

def book (p : Nat) : List Nat :=
  match p with
  | 12 => [14, 5, 3, 2, 2, 14, 5, 3, 3, 14, 7, 5, 1, 0, 7, 5, 5, 0, 2, 14, 4, 7, 1, 0, 7, 1, 4, 11, 6, 4, 12, 11, 6, 11, 12, 13, 11, 12, 13, 4, 9, 12, 8, 6, 13, 9, 8, 6, 13, 10, 9, 8]
  | 13 => [2, 14, 4, 5, 0, 14, 5, 4, 1, 0, 14, 4, 1, 0, 7, 14, 5, 1, 2, 0, 3, 7, 1, 0, 7, 11, 3, 1, 6, 15, 11, 3, 6, 3, 13, 15, 11, 12, 13, 6, 8, 6, 12, 13, 10, 8, 6, 9, 13, 8, 9, 10, 12, 9, 8, 10]
  | 14 => [1, 5, 3, 4, 0, 4, 3, 5, 3, 0, 4, 7, 4, 0, 1, 7, 5, 2, 1, 0, 6, 7, 15, 0, 7, 16, 15, 2, 15, 16, 12, 2, 16, 12, 6, 15, 8, 15, 6, 16, 9, 14, 13, 12, 9, 8, 14, 13, 11, 10, 9, 14, 14, 10, 8, 9, 13, 9, 11, 10]
  | 15 => [1, 3, 4, 16, 0, 16, 4, 3, 0, 7, 16, 4, 2, 0, 1, 7, 3, 0, 7, 2, 7, 9, 10, 0, 7, 9, 2, 10, 6, 2, 5, 9, 6, 10, 5, 13, 8, 6, 13, 5, 8, 6, 13, 15, 12, 14, 17, 15, 13, 15, 14, 8, 11, 17, 15, 8, 15, 17, 12, 11, 14, 12, 11, 17]

  | _ => []

def code (p : Nat) (r : Fin 4) (j : Fin (p+1)) := ((book p)[4*j.val+r.val]?).getD 0

def Sound (p : Nat) : Prop :=
  ∀ (r : Fin 4) (j : Fin (p+1)),
    code p r j<p+3 ∧
    (code p r j<p+1 →
      let d:=gap j.val (code p r j)
      (if r=0 then 1≤d ∧ d≤2 else 2≤d ∧ d≤5)) ∧
    ∀ (s : Fin 4) (k : Fin (p+1)), code p r j=code p s k →
      (r=s ∧ j=k) ∨ (0<gap j.val k.val ∧ gap j.val k.val≤(if r=s then 1 else 4))

instance (p : Nat) : Decidable (Sound p) := by unfold Sound; infer_instance

theorem sound (p : Nat) (lo : 12≤p) (hi : p≤15) : Sound p := by
  have h : p=12 ∨ p=13 ∨ p=14 ∨ p=15 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

private def core (r s : Fin 4) (d : Nat) : List (Fin 4) :=
  match r.val,s.val,d with
  | 0,0,1 => [0]
  | 0,1,1 => [0, 1]
  | 0,1,2 => [0, 1]
  | 0,1,3 => [0, 2, 1]
  | 0,1,4 => [0, 2, 3, 1]
  | 0,2,1 => [0, 2]
  | 0,2,2 => [0, 2]
  | 0,2,3 => [0, 1, 2]
  | 0,2,4 => [0, 1, 3, 2]
  | 0,3,1 => [0, 3]
  | 0,3,2 => [0, 3]
  | 0,3,3 => [0, 1, 3]
  | 0,3,4 => [0, 1, 2, 3]
  | 1,0,1 => [1, 0]
  | 1,0,2 => [1, 0]
  | 1,0,3 => [1, 2, 0]
  | 1,0,4 => [1, 2, 3, 0]
  | 1,1,1 => [1]
  | 1,2,1 => [1, 2]
  | 1,2,2 => [1, 2]
  | 1,2,3 => [1, 0, 2]
  | 1,2,4 => [1, 0, 3, 2]
  | 1,3,1 => [1, 3]
  | 1,3,2 => [1, 3]
  | 1,3,3 => [1, 0, 3]
  | 1,3,4 => [1, 0, 2, 3]
  | 2,0,1 => [2, 0]
  | 2,0,2 => [2, 0]
  | 2,0,3 => [2, 1, 0]
  | 2,0,4 => [2, 1, 3, 0]
  | 2,1,1 => [2, 1]
  | 2,1,2 => [2, 1]
  | 2,1,3 => [2, 0, 1]
  | 2,1,4 => [2, 0, 3, 1]
  | 2,2,1 => [2]
  | 2,3,1 => [2, 3]
  | 2,3,2 => [2, 3]
  | 2,3,3 => [2, 0, 3]
  | 2,3,4 => [2, 0, 1, 3]
  | 3,0,1 => [3, 0]
  | 3,0,2 => [3, 0]
  | 3,0,3 => [3, 1, 0]
  | 3,0,4 => [3, 1, 2, 0]
  | 3,1,1 => [3, 1]
  | 3,1,2 => [3, 1]
  | 3,1,3 => [3, 0, 1]
  | 3,1,4 => [3, 0, 2, 1]
  | 3,2,1 => [3, 2]
  | 3,2,2 => [3, 2]
  | 3,2,3 => [3, 0, 2]
  | 3,2,4 => [3, 0, 1, 2]
  | 3,3,1 => [3]

  | _,_,_ => []

private def roads : Roads 4 where
  rows := id
  edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  mask r s := if r=s then 2 else 30
  routes := core

private theorem valid : roads.Valid 5 := by decide +kernel

private theorem closed (r s : Fin 4) (d : Fin 5) :
    0<d.val → d.val≤(if r=s then 1 else 4) → roads.conflict r s d.val=true := by
  revert r s d
  decide +kernel

private theorem noLoop (r s : Fin 4) : adjacency roads.edges r s → r≠s := by
  revert r s
  decide +kernel

private def guardEdge : Option (Fin 4) → Option (Fin 4) → Prop
  | some a,some b => a≠b
  | none,some b | some b,none => b=0
  | none,none => False

private instance (a b : Option (Fin 4)) : Decidable (guardEdge a b) := by
  cases a <;> cases b <;> simp only [guardEdge] <;> infer_instance

private def guardWalk (forward : Bool) (r : Fin 4) (d : Nat) : List (Option (Fin 4)) :=
  let L : List (Option (Fin 4)) := match r.val,d with
    | 0,1 => [some 0, none]
    | 0,2 => [some 0, none]
    | 1,2 => [some 1, some 0, none]
    | 1,3 => [some 1, some 0, none]
    | 1,4 => [some 1, some 2, some 0, none]
    | 1,5 => [some 1, some 2, some 3, some 0, none]
    | 2,2 => [some 2, some 0, none]
    | 2,3 => [some 2, some 0, none]
    | 2,4 => [some 2, some 1, some 0, none]
    | 2,5 => [some 2, some 1, some 3, some 0, none]
    | 3,2 => [some 3, some 0, none]
    | 3,3 => [some 3, some 0, none]
    | 3,4 => [some 3, some 1, some 0, none]
    | 3,5 => [some 3, some 1, some 2, some 0, none]

    | _,_ => []
  if forward then L else L.reverse

private theorem guardData (forward : Bool) (r : Fin 4) (d : Nat)
    (h : if r=0 then 1≤d ∧ d≤2 else 2≤d ∧ d≤5) :
    d≤(guardWalk forward r d).length ∧ (guardWalk forward r d).length≤d+1 ∧
      atIndex none (guardWalk forward r d) 0=(if forward then some r else none) ∧
      atIndex none (guardWalk forward r d) ((guardWalk forward r d).length-1)=(if forward then none else some r) ∧
      Chain none (guardWalk forward r d) guardEdge := by
  have ready : ∀ (f : Bool) (r : Fin 4) (d : Fin 6),
      (if r=0 then 1≤d.val ∧ d.val≤2 else 2≤d.val ∧ d.val≤5) →
      d.val≤(guardWalk f r d.val).length ∧ (guardWalk f r d.val).length≤d.val+1 ∧
      atIndex none (guardWalk f r d.val) 0=(if f then some r else none) ∧
      atIndex none (guardWalk f r d.val) ((guardWalk f r d.val).length-1)=(if f then none else some r) ∧
      Chain none (guardWalk f r d.val) guardEdge := by decide +kernel
  exact ready forward r ⟨d,by split at h <;> omega⟩ h

#print axioms sound
theorem prepare {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (lo : 12≤p) (hi : p≤15) (center : Fin 4)
    (clique : ∀ i j : Fin 4,i≠j → G.Adj (Q.vertex i) (Q.vertex j)) :
    ∃ keep : Finset (Fin (p+1)), (∑ r : Fin 4,contacts P (Q.vertex r))≤keep.card+2 ∧
      ∀ i ∈ keep,∀ z : ThreeSegmentFan.Exterior P Q apart,
        G.Adj (Q.vertex center) z.val.val → ¬G.Adj z.val.val (P.vertex i) := by
  classical
  let σ := Equiv.swap 0 center
  let f := fun i=>Q.vertex (σ i)
  have f0 : f 0=Q.vertex center := by simp [f,σ]
  have fInj : Function.Injective f := Q.injective.comp σ.injective
  have fEdge (i j : Fin 4) (e : i≠j) : G.Adj (f i) (f j) := clique _ _ (σ.injective.ne e)
  let C := {a : Fin 4 × Fin (p+1) // G.Adj (f a.1) (P.vertex a.2)}
  let shift (a : C) := code p a.val.1 a.val.2
  have certificate := sound p lo hi
  have notBefore (a b : C) (same : shift a=shift b) (early : a.val.2.val<b.val.2.val) : False := by
    rcases (certificate _ _).2.2 _ _ same with ⟨_,col⟩|⟨positive,upper⟩
    · rw [col] at early;omega
    have dist : gap a.val.2.val b.val.2.val=b.val.2.val-a.val.2.val := by unfold gap;omega
    rw [dist] at positive upper
    have limit : b.val.2.val-a.val.2.val<5 := by split at upper <;> omega
    exact Odd29ContactRoutes.blocked G P roads valid f fInj (fun i j=>apart i _)
      (fun i j e=>fEdge i j (noLoop i j e)) absent a.val.1 b.val.1 a.val.2 b.val.2 early limit
      (closed _ _ ⟨_,limit⟩ positive upper) ⟨a.property,b.property⟩
  have shiftOnce : Function.Injective shift := by
    intro a b same
    by_cases early : a.val.2.val<b.val.2.val
    · exact (notBefore a b same early).elim
    by_cases later : b.val.2.val<a.val.2.val
    · exact (notBefore b a same.symm later).elim
    rcases (certificate _ _).2.2 _ _ same with ⟨row,col⟩|⟨positive,_⟩
    · exact Subtype.ext (Prod.ext row col)
    unfold gap at positive
    omega
  let keep : Finset (Fin (p+1)) := Finset.univ.filter (fun i=>∃ a : C,shift a=i.val)
  have atKeep {i : Fin (p+1)} : i∈keep ↔ ∃ a : C,shift a=i.val := by simp [keep]
  let encode (a : C) : {i // i∈keep} ⊕ Fin 2 :=
    if h : shift a<p+1 then Sum.inl ⟨⟨shift a,h⟩,atKeep.mpr ⟨a,rfl⟩⟩
    else Sum.inr ⟨shift a-(p+1),by
      have hmax : shift a<p+3 := (certificate a.val.1 a.val.2).1
      omega⟩
  let decode : {i // i∈keep} ⊕ Fin 2 → Nat :=
    Sum.elim (fun i=>i.val.val) (fun j=>j.val+(p+1))
  have recovers (a : C) : decode (encode a)=shift a := by
    unfold encode
    split
    · rfl
    · dsimp [decode]; omega
  have cardCode := Fintype.card_le_of_injective encode
    (fun (a b : C) h=>shiftOnce ((recovers a).symm.trans ((congrArg decode h).trans (recovers b))))
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at cardCode
  let index : C ≃ (Σ i : Fin 4,{j : Fin (p+1) // G.Adj (f i) (P.vertex j)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 4,contacts P (Q.vertex (σ r))) at cardRows
  rw [Equiv.sum_comp σ (fun i=>contacts P (Q.vertex i))] at cardRows
  refine ⟨keep,by omega,?_⟩
  intro i hit z touch into
  obtain ⟨a,mapped⟩ := atKeep.mp hit
  let k := a.val.1
  let j := a.val.2
  let d := gap j.val i.val
  have mapped' : code p k j=i.val := mapped
  have shiftRange := (certificate k j).2.1 (by rw [mapped']; exact i.isLt)
  rw [mapped'] at shiftRange
  have possible : if k=0 then 1≤d ∧ d≤2 else 2≤d ∧ d≤5 := shiftRange
  let tag : Option (Fin 4) → V := fun x=>x.elim z.val.val f
  have once : Function.Injective tag := by
    intro x y eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (z.property (σ y) (Subtype.ext eq.symm)).elim
    | some x =>
      cases y with
      | none => exact (z.property (σ x) (Subtype.ext eq)).elim
      | some y => exact congrArg some (fInj eq)
  have hitZero : G.Adj (f 0) z.val.val := f0.symm ▸ touch
  have physical (x y : Option (Fin 4)) (edge : guardEdge x y) : G.Adj (tag x) (tag y) := by
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y => change y=0 at edge; subst y; exact hitZero.symm
    | some x =>
      cases y with
      | none => change x=0 at edge; subst x; exact hitZero
      | some y => exact fEdge x y edge
  have contradiction (forward : Bool) (x y : Fin (p+1)) (before : x.val<y.val)
      (distance : d=y.val-x.val)
      (left : G.Adj (P.vertex x) (tag (if forward then some k else none)))
      (right : G.Adj (tag (if forward then none else some k)) (P.vertex y)) : False := by
    let R := guardWalk forward k d
    obtain ⟨low,high,first,last,chain⟩ := guardData forward k d possible
    let n := R.length-1
    have sizeR : R.length=n+1 := by
      have pos : 1≤d := by omega
      dsimp [n,R]
      omega
    obtain ⟨U,vertices⟩ := carrier G tag once none R guardEdge chain physical n sizeR
    have safe (s : Fin (p+1)) (b : Fin (n+1)) : P.vertex s≠U.vertex b := by
      rw [vertices]
      generalize atIndex none R b.val=zTag
      cases zTag with
      | none => exact z.val.property s
      | some l => exact apart s (σ l)
    have firstU : U.vertex ⟨0,by omega⟩=tag (if forward then some k else none) := by
      rw [vertices];exact congrArg tag first
    have lastU : U.vertex ⟨n,by omega⟩=tag (if forward then none else some k) := by
      rw [vertices];exact congrArg tag last
    exact absent (bridge_detour P U safe x y before
      (by dsimp [n,R];omega) (by dsimp [n,R];omega)
      (by rwa [firstU]) (by rwa [lastU]))
  have pos : 1≤d := by split at possible <;> omega
  dsimp [d,gap] at pos
  by_cases order : j.val < i.val
  · exact contradiction true j i order (by dsimp [d,gap];omega) a.property.symm into
  exact contradiction false i j (by omega) (by dsimp [d,gap];omega) into.symm a.property

#print axioms prepare
end Erdos556External.C18CliqueKeep
