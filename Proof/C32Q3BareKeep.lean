module
import all C32Q3BareShift

namespace Erdos556External.C32Q3BareKeep

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def bare : Roads 4 where
  rows := id
  edges := [(0,1),(1,2),(2,3)]
  mask a b :=
    let d := a.val-b.val+(b.val-a.val)
    2^d+2^(d+1)
  routes a b _ :=
    match a.val,b.val with
    | 0,0 => [0]
    | 0,1 => [0, 1]
    | 0,2 => [0, 1, 2]
    | 0,3 => [0, 1, 2, 3]
    | 1,0 => [1, 0]
    | 1,1 => [1]
    | 1,2 => [1, 2]
    | 1,3 => [1, 2, 3]
    | 2,0 => [2, 1, 0]
    | 2,1 => [2, 1]
    | 2,2 => [2]
    | 2,3 => [2, 3]
    | 3,0 => [3, 2, 1, 0]
    | 3,1 => [3, 2, 1]
    | 3,2 => [3, 2]
    | 3,3 => [3]
    | _,_ => []

private theorem valid : bare.Valid 5 := by decide +kernel

private theorem physical {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    ∀ a b,adjacency bare.edges a b → G.Adj (Q.vertex a) (Q.vertex b) := by
  intro a b edge
  rcases edge with forward|backward
  · change (a,b)∈[(0,1),(1,2),(2,3)] at forward
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at forward
    rcases forward with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Q.step 0
    · exact Q.step 1
    exact Q.step 2
  change (b,a)∈[(0,1),(1,2),(2,3)] at backward
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at backward
  rcases backward with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (Q.step 0).symm
  · exact (Q.step 1).symm
  exact (Q.step 2).symm

private theorem conflict (r s : Fin 4) (k : Fin 5) :
    0<k.val → r.val-s.val+(s.val-r.val)≤k.val →
    k.val≤r.val-s.val+(s.val-r.val)+1 → bare.conflict r s k.val=true := by
  fin_cases r <;> fin_cases s <;> fin_cases k <;> decide +kernel

private theorem touch_excluded {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P) :
    C32Q3BareShift.Excluded (fun r a=>∃ i : Fin (p+1),i.val=a ∧ G.Adj (Q.vertex r) (P.vertex i)) := by
  intro r s a b ha hb different low high
  obtain ⟨i,rfl,hitI⟩ := ha
  obtain ⟨j,rfl,hitJ⟩ := hb
  have hi := r.isLt
  have hj := s.isLt
  by_cases ordered : i.val < j.val
  · have width : j.val-i.val<5 := by omega
    have checked := conflict r s ⟨j.val-i.val,width⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    exact (Odd29ContactRoutes.blocked G P bare valid Q.vertex Q.injective apart (physical G Q) absent
      r s i j ordered width checked) ⟨hitI,hitJ⟩
  have width : i.val-j.val<5 := by omega
  have checked := conflict s r ⟨i.val-j.val,width⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  exact (Odd29ContactRoutes.blocked G P bare valid Q.vertex Q.injective apart (physical G Q) absent
    s r j i (by omega) width checked) ⟨hitJ,hitI⟩

private def guardEdge : Option (Fin 4) → Option (Fin 4) → Prop
  | some a,some b => adjacency bare.edges a b
  | none,some b | some b,none => b=1
  | none,none => False

private instance (a b : Option (Fin 4)) : Decidable (guardEdge a b) := by
  cases a <;> cases b <;> simp only [guardEdge] <;> infer_instance

private def guardWalk (k : Fin 4) : List (Option (Fin 4)) :=
  match k.val with
  | 0 => [some 0,some 1,none]
  | 1 => [some 1,none]
  | 2 => [some 2,some 1,none]
  | _ => [some 3,some 2,some 1,none]

private theorem guard_data (A : Fin 4 → Nat → Prop) (k : Fin 4) (a : Nat) :
    C32Q3BareShift.offset A k a≤(guardWalk k).length ∧
    (guardWalk k).length≤C32Q3BareShift.offset A k a+1 ∧
    atIndex none (guardWalk k) 0=some k ∧
    atIndex none (guardWalk k) ((guardWalk k).length-1)=none ∧
    Chain none (guardWalk k) guardEdge := by
  classical
  refine ⟨?_,?_,?_⟩
  · fin_cases k <;> simp [guardWalk,C32Q3BareShift.offset] <;> split <;> omega
  · fin_cases k <;> simp [guardWalk,C32Q3BareShift.offset] <;> split <;> omega
  fin_cases k <;> decide +kernel

theorem prepare_one {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P) :
    ∃ keep : Finset (Fin (p+1)), (∑ r : Fin 4,contacts P (Q.vertex r))≤keep.card+4 ∧
      ∀ i ∈ keep,∀ z : ThreeSegmentFan.Exterior P Q apart,
        G.Adj (Q.vertex 1) z.val.val → ¬G.Adj z.val.val (P.vertex i) := by
  classical
  let C := {a : Fin 4 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  let A (r : Fin 4) (a : Nat) := ∃ i : Fin (p+1),i.val=a ∧ G.Adj (Q.vertex r) (P.vertex i)
  let shift (a : C) := a.val.2.val+C32Q3BareShift.offset A a.val.1 a.val.2.val
  have shiftOnce : Function.Injective shift := by
    intro a b same
    obtain ⟨row,col⟩ := C32Q3BareShift.one_to_one A (touch_excluded G P Q apart absent)
      a.val.1 b.val.1 a.val.2.val b.val.2.val ⟨a.val.2,rfl,a.property⟩ ⟨b.val.2,rfl,b.property⟩ same
    exact Subtype.ext (Prod.ext row (Fin.ext col))
  let keep : Finset (Fin (p+1)) := Finset.univ.filter (fun i=>∃ a : C,shift a=i.val)
  have atKeep {i : Fin (p+1)} : i∈keep ↔ ∃ a : C,shift a=i.val := by simp [keep]
  let code (a : C) : {i // i∈keep} ⊕ Fin 4 :=
    if h : shift a<p+1 then Sum.inl ⟨⟨shift a,h⟩,atKeep.mpr ⟨a,rfl⟩⟩
    else Sum.inr ⟨shift a-(p+1),by
      have col := a.val.2.isLt
      have maxOffset := (C32Q3BareShift.offset_limits A a.val.1 a.val.2.val).2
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
  have gap : j.val+C32Q3BareShift.offset A k j.val=i.val := mapped
  have order : j.val < i.val := by have h := (C32Q3BareShift.offset_limits A k j.val).1; omega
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
  have guard_physical (x y : Option (Fin 4)) (edge : guardEdge x y) : G.Adj (tag x) (tag y) := by
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y => change y=1 at edge; subst y; exact touch.symm
    | some x =>
      cases y with
      | none => change x=1 at edge; subst x; exact touch
      | some y => exact physical G Q x y edge
  let R := guardWalk k
  obtain ⟨low,high,first,last,chain⟩ := guard_data A k j.val
  let n := R.length-1
  have sizeR : R.length=n+1 := by
    have h := (C32Q3BareShift.offset_limits A k j.val).1
    dsimp [n,R]
    omega
  obtain ⟨U,vertices⟩ := carrier G tag once none R (guardEdge) chain guard_physical n sizeR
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


theorem prepare {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (r : Fin 4) (central : r=1 ∨ r=2) :
    ∃ keep : Finset (Fin (p+1)), (∑ k : Fin 4,contacts P (Q.vertex k))≤keep.card+4 ∧
      ∀ i ∈ keep,∀ z : ThreeSegmentFan.Exterior P Q apart,
        G.Adj (Q.vertex r) z.val.val → ¬G.Adj z.val.val (P.vertex i) := by
  classical
  rcases central with rfl|rfl
  · exact prepare_one G P Q apart absent
  let e : Fin 4 ≃ Fin 4 :=
    ⟨Fin.rev,Fin.rev,fun j=>by fin_cases j <;> rfl,fun j=>by fin_cases j <;> rfl⟩
  let R : Path G.Adj 4 := ⟨Q.vertex ∘ e,e.injective |> Q.injective.comp,by
    intro i
    fin_cases i
    · exact (Q.step 2).symm
    · exact (Q.step 1).symm
    exact (Q.step 0).symm⟩
  have apartR : ∀ i j,P.vertex i≠R.vertex j := fun i j=>apart i (e j)
  obtain ⟨keep,counted,safe⟩ := prepare_one G P R apartR absent
  have sum := Equiv.sum_comp e (fun j=>contacts P (Q.vertex j))
  change (∑ j : Fin 4,contacts P (R.vertex j)) = _ at sum
  rw [sum] at counted
  refine ⟨keep,counted,?_⟩
  intro i hit z touch
  let z' : ThreeSegmentFan.Exterior P R apartR := ⟨z.val,fun j=>z.property (e j)⟩
  exact safe i hit z' touch

#print axioms prepare
end Erdos556External.C32Q3BareKeep
