module
import all C36Q3Windows

namespace Erdos556External.C32Q3ContactKeep

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes C36Q3WindowData
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def center (mode : Fin 4) : Fin 4 :=
  if mode=2 then 2 else 1

def offset (mode k : Fin 4) : Nat :=
  match k.val with
  | 0 => if mode=2 then 3 else 2
  | 1 => if mode=2 then 2 else 1
  | 2 => if mode=2 then 1 else 3
  | _ => 4

private theorem offset_positive (mode k : Fin 4) : 1≤offset mode k ∧ offset mode k≤4 := by
  fin_cases mode <;> fin_cases k <;> decide

private theorem conflict_of_gap (mode : Fin 4) (a b : Fin 4)
    (before : offset mode b<offset mode a) :
    (roads mode).conflict a b (offset mode a-offset mode b)=true := by
  revert before
  fin_cases mode <;> fin_cases a <;> fin_cases b <;> decide +kernel

private theorem offset_injective (mode : Fin 4) : Function.Injective (offset mode) := by
  change ∀ a b : Fin 4,offset mode a=offset mode b → a=b
  fin_cases mode <;> decide +kernel

private def guardEdge (mode : Fin 4) : Option (Fin 4) → Option (Fin 4) → Prop
  | some a,some b => adjacency (roads mode).edges a b
  | none,some b | some b,none => b=center mode
  | none,none => False

private instance (mode : Fin 4) (a b : Option (Fin 4)) : Decidable (guardEdge mode a b) := by
  cases a <;> cases b <;> simp only [guardEdge] <;> infer_instance

private def guardWalk (mode k : Fin 4) : List (Option (Fin 4)) :=
  let core : List (Option (Fin 4)) := if mode=2 then
    match k.val with
    | 0 => [some 2,some 1,some 0]
    | 1 => [some 2,some 1]
    | 2 => [some 2]
    | _ => [some 2,some 1,some 3]
    else match k.val with
    | 0 => [some 1,some 0]
    | 1 => [some 1]
    | 2 => [some 1,some 2]
    | _ => [some 1,some 2,some 3]
  core.reverse ++ [none]

private theorem guard_data (mode k : Fin 4) :
    offset mode k≤(guardWalk mode k).length ∧
    (guardWalk mode k).length≤offset mode k+1 ∧
    atIndex none (guardWalk mode k) 0=some k ∧
    atIndex none (guardWalk mode k) ((guardWalk mode k).length-1)=none ∧
    Chain none (guardWalk mode k) (guardEdge mode) := by
  fin_cases mode <;> fin_cases k <;> decide +kernel

theorem prepare {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j)) :
    ∃ keep : Finset (Fin (p+1)), (∑ r : Fin 4,contacts P (Q.vertex r))≤keep.card+4 ∧
      ∀ i ∈ keep,∀ z : ThreeSegmentFan.Exterior P Q apart,
        G.Adj (Q.vertex (center mode)) z.val.val → ¬G.Adj z.val.val (P.vertex i) := by
  classical
  let C := {a : Fin 4 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  let shift (a : C) := a.val.2.val+offset mode a.val.1
  have rowIndex : (roads mode).rows=id := by fin_cases mode <;> rfl
  have shiftOnce : Function.Injective shift := by
    intro a b same
    by_cases early : a.val.2.val<b.val.2.val
    · have pos : offset mode b.val.1<offset mode a.val.1 := by dsimp [shift] at same; omega
      have gap : b.val.2.val-a.val.2.val=offset mode a.val.1-offset mode b.val.1 := by
        dsimp [shift] at same
        omega
      have limit : b.val.2.val-a.val.2.val<5 := by
        rw [gap]
        have := (offset_positive mode a.val.1).2
        omega
      have certified := conflict_of_gap mode a.val.1 b.val.1 pos
      have no := Odd29ContactRoutes.blocked G P (roads mode) (C36Q3WindowData.valid mode)
        Q.vertex Q.injective apart edges absent a.val.1 b.val.1 a.val.2 b.val.2 early limit (gap ▸ certified)
      rw [rowIndex] at no
      exact (no ⟨a.property,b.property⟩).elim
    by_cases early' : b.val.2.val<a.val.2.val
    · have pos : offset mode a.val.1<offset mode b.val.1 := by dsimp [shift] at same; omega
      have gap : a.val.2.val-b.val.2.val=offset mode b.val.1-offset mode a.val.1 := by
        dsimp [shift] at same
        omega
      have limit : a.val.2.val-b.val.2.val<5 := by
        rw [gap]
        have := (offset_positive mode b.val.1).2
        omega
      have certified := conflict_of_gap mode b.val.1 a.val.1 pos
      have no := Odd29ContactRoutes.blocked G P (roads mode) (C36Q3WindowData.valid mode)
        Q.vertex Q.injective apart edges absent b.val.1 a.val.1 b.val.2 a.val.2 early' limit (gap ▸ certified)
      rw [rowIndex] at no
      exact (no ⟨b.property,a.property⟩).elim
    have column : a.val.2=b.val.2 := Fin.ext (by omega)
    have row : a.val.1=b.val.1 := offset_injective mode (by dsimp [shift] at same; omega)
    exact Subtype.ext (Prod.ext row column)
  let keep : Finset (Fin (p+1)) := Finset.univ.filter (fun i=>∃ a : C,shift a=i.val)
  have atKeep {i : Fin (p+1)} : i∈keep ↔ ∃ a : C,shift a=i.val := by simp [keep]
  let code (a : C) : {i // i∈keep} ⊕ Fin 4 :=
    if h : shift a<p+1 then Sum.inl ⟨⟨shift a,h⟩,atKeep.mpr ⟨a,rfl⟩⟩
    else Sum.inr ⟨shift a-(p+1),by
      have col := a.val.2.isLt
      have maxOffset := (offset_positive mode a.val.1).2
      dsimp [shift]
      omega⟩
  let decode : {i // i∈keep} ⊕ Fin 4 → Nat :=
    Sum.elim (fun i=>i.val.val) (fun j=>j.val+(p+1))
  have recovers (a : C) : decode (code a)=shift a := by
    unfold code
    split
    · rfl
    · dsimp [decode]; omega
  have cardCode := Fintype.card_le_of_injective code
    (fun (a b : C) h=>shiftOnce ((recovers a).symm.trans ((congrArg decode h).trans (recovers b))))
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at cardCode
  let index : C ≃ (Σ i : Fin 4,{j : Fin (p+1) // G.Adj (Q.vertex i) (P.vertex j)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 4,contacts P (Q.vertex r)) at cardRows
  refine ⟨keep,by omega,?_⟩
  intro i hit z touch into
  obtain ⟨a,mapped⟩ := atKeep.mp hit
  let k := a.val.1
  let j := a.val.2
  have gap : j.val+offset mode k=i.val := mapped
  have order : j.val < i.val := by have h := (offset_positive mode k).1; omega
  let tag : Option (Fin 4) → V := fun x=>x.elim z.val.val Q.vertex
  have once : Function.Injective tag := by
    intro x y eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (z.property y (Subtype.ext eq.symm)).elim
    | some x =>
      cases y with
      | none => exact (z.property x (Subtype.ext eq)).elim
      | some y => exact congrArg some (Q.injective eq)
  have physical (x y : Option (Fin 4)) (edge : guardEdge mode x y) : G.Adj (tag x) (tag y) := by
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y => change y=center mode at edge; subst y; exact touch.symm
    | some x =>
      cases y with
      | none => change x=center mode at edge; subst x; exact touch
      | some y => exact edges x y edge
  let R := guardWalk mode k
  obtain ⟨low,high,first,last,chain⟩ := guard_data mode k
  let n := R.length-1
  have sizeR : R.length=n+1 := by
    have h := (offset_positive mode k).1
    dsimp [n,R]
    omega
  obtain ⟨U,vertices⟩ := carrier G tag once none R (guardEdge mode) chain physical n sizeR
  have safe (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠U.vertex b := by
    rw [vertices]
    generalize atIndex none R b.val=zTag
    cases zTag with
    | none => exact z.val.property a
    | some k => exact apart a k
  have firstU : U.vertex ⟨0,by omega⟩=Q.vertex k := by rw [vertices];exact congrArg tag first
  have lastU : U.vertex ⟨n,by omega⟩=z.val.val := by rw [vertices];exact congrArg tag last
  have growth := bridge_detour P U safe j i order
    (by dsimp [n,R];omega) (by dsimp [n,R];omega)
    (by rw [firstU]; exact a.property.symm)
    (by rwa [lastU])
  exact absent growth

#print axioms prepare
end Erdos556External.C32Q3ContactKeep
