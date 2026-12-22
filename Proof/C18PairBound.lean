module
import all C32Q3BareKeep
namespace Erdos556External.C18PairBound
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

private def allowed (k : Fin 5) : Option (Fin 5) → Option (Fin 5) → Prop
  | some a,some b => a.val+1=b.val
  | none,some b | some b,none => b=k
  | none,none => False

private instance (k : Fin 5) (a b : Option (Fin 5)) : Decidable (allowed k a b) := by
  cases a <;> cases b <;> simp only [allowed] <;> infer_instance

private def first (k : Fin 5) : List (Option (Fin 5)) :=
  match k.val with
  | 0 => [some 0,none]
  | 1 => [some 0,some 1,none]
  | 2 => [some 0,some 1,some 2,none]
  | 3 => [some 0,some 1,some 2,some 3,none]
  | _ => [some 0,some 1,some 2,some 3,some 4,none]

private def last (k : Fin 5) : List (Option (Fin 5)) :=
  match k.val with
  | 0 => [none,some 0,some 1,some 2,some 3,some 4]
  | 1 => [none,some 1,some 2,some 3,some 4]
  | 2 => [none,some 2,some 3,some 4]
  | 3 => [none,some 3,some 4]
  | _ => [none,some 4]

private def walk (k : Fin 5) (external start : Bool) :=
  if external then (if start then first k else last k)
  else if start then [some 0,some 1] else [some 1,some 2,some 3,some 4]

private def length (k : Fin 5) (external start : Bool) :=
  if external then (if start then k.val+1 else 5-k.val) else (if start then 1 else 3)

private theorem valid (k : Fin 5) (external start : Bool) :
    let L := walk k external start
    let d := length k external start
    let v := if external then (none : Option (Fin 5)) else some 1
    L.length=d+1 ∧ 1≤d ∧ d≤5 ∧
      atIndex none L 0=(if start then some 0 else v) ∧
      atIndex none L d=(if start then v else some 4) ∧ Chain none L (allowed k) := by
  revert k external start
  decide +kernel

theorem bounded {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (roof : p≤15)
    (i j : Fin (p+1)) (sep : i.val+8=j.val)
    (left : G.Adj (P.vertex i) (Q.vertex 0)) (right : G.Adj (Q.vertex 4) (P.vertex j))
    (z : Exterior P Q apart) (k : Fin 5) (hit : G.Adj (Q.vertex k) z.val.val)
    (external : Bool) : contacts P (if external then z.val.val else Q.vertex 1)≤7 := by
  classical
  let tag : Option (Fin 5) → V := fun x=>x.elim z.val.val Q.vertex
  let v : Option (Fin 5) := if external then none else some 1
  let x := tag v
  have once : Function.Injective tag := by
    intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (z.property b (Subtype.ext eq.symm)).elim
    | some a =>
      cases b with
      | none => exact (z.property a (Subtype.ext eq)).elim
      | some b => exact congrArg some (Q.injective eq)
  have clear (i : Fin (p+1)) (a : Option (Fin 5)) : P.vertex i≠tag a := by
    cases a with
    | none => exact z.val.property i
    | some a => exact apart i a
  have physical (a b : Option (Fin 5)) (edge : allowed k a b) : G.Adj (tag a) (tag b) := by
    cases a with
    | none =>
      cases b with
      | none => exact edge.elim
      | some b => change b=k at edge; subst b; exact hit.symm
    | some a =>
      cases b with
      | none => change a=k at edge; subst a; exact hit
      | some b =>
        change a.val+1=b.val at edge
        let t : Fin 4 := ⟨a.val,by have := b.isLt;omega⟩
        have h := Q.step t
        change G.Adj (Q.vertex t.castSucc) (Q.vertex t.succ) at h
        rw [show t.castSucc=a from Fin.ext rfl,show t.succ=b from Fin.ext edge] at h
        exact h
  have avoid (start : Bool) (a b : Fin (p+1))
      (step : a.val+length k external start ≤ b.val ∧ b.val ≤ a.val+length k external start+1)
      (enter : G.Adj (P.vertex a) (tag (if start then some 0 else v)))
      (leave : G.Adj (tag (if start then v else some 4)) (P.vertex b)) : False := by
    obtain ⟨size,lo,hi,beginning,ending,chain⟩ := valid k external start
    obtain ⟨T,tags⟩ := carrier G tag once none (walk k external start) (allowed k) chain physical
      (length k external start) size
    have safe (s : Fin (p+1)) (t : Fin (length k external start+1)) : P.vertex s≠T.vertex t := by
      rw [tags]; exact clear s _
    have firstT : T.vertex ⟨0,by omega⟩=tag (if start then some 0 else v) := by
      rw [tags];exact congrArg tag beginning
    have lastT : T.vertex ⟨length k external start,by omega⟩=tag (if start then v else some 4) := by
      rw [tags];exact congrArg tag ending
    exact standard (bridge_detour P T safe a b (by omega) (by omega) (by omega)
      (by rwa [firstT]) (by rwa [lastT]))
  let C := {a : Fin (p+1) // G.Adj x (P.vertex a)}
  have skip : ∃ t : Fin 8,∀ a : C,a.val.val/2≠t.val := by
    have details := j.isLt
    let l := length k external true
    let r := length k external false
    have h : 1≤l ∧ l≤5 ∧ 1≤r ∧ r≤5 ∧ (l+r=6 ∨ l+r=4) := by
      have t := k.isLt
      dsimp [l,r,length]
      cases external <;> simp <;> omega
    by_cases even : (i.val+l)%2=0
    · refine ⟨⟨(i.val+l)/2,by omega⟩,?_⟩
      intro a eq
      change a.val.val/2=(i.val+l)/2 at eq
      exact avoid true i a.val (by change i.val+l≤_ ∧ _ ≤ i.val+l+1;omega) left a.property
    refine ⟨⟨(j.val-r-1)/2,by omega⟩,?_⟩
    intro a eq
    change a.val.val/2=(j.val-r-1)/2 at eq
    exact avoid false a.val j (by change a.val.val+r≤_ ∧ _≤a.val.val+r+1;omega) a.property.symm right
  obtain ⟨t,miss⟩ := skip
  let encode (a : C) : Fin 8 := ⟨a.val.val/2,by have := a.val.isLt;omega⟩
  have noStep (a b : C) (next : a.val.val+1=b.val.val) : False := by
    let T : Path G.Adj 1 := ⟨fun _=>x,fun _ _ _=>Subsingleton.elim _ _,fun k=>Fin.elim0 k⟩
    exact standard (bridge_detour P (r:=0) T (fun s _=>clear s v) a.val b.val
      (by omega) (by omega) (by omega) a.property.symm b.property)
  have unique : Function.Injective encode := by
    intro a b eq
    have same : a.val.val/2=b.val.val/2 := congrArg Fin.val eq
    have one : a.val.val+1≠b.val.val := noStep a b
    have two : b.val.val+1≠a.val.val := noStep b a
    exact Subtype.ext (Fin.ext (by omega))
  let B := (Finset.univ : Finset (Fin 8)).erase t
  let pack (a : C) : {y // y∈B} := ⟨encode a,Finset.mem_erase.mpr
    ⟨fun eq=>miss a (congrArg Fin.val eq),Finset.mem_univ _⟩⟩
  have count := Fintype.card_le_of_injective pack (fun _ _ eq=>unique (congrArg Subtype.val eq))
  rw [Fintype.card_coe,show B.card=7 by simp [B]] at count
  have equality : (if external then z.val.val else Q.vertex 1)=x := by cases external <;> rfl
  rw [equality]
  exact count
#print axioms bounded
end Erdos556External.C18PairBound
