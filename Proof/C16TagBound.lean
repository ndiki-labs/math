module
import all Odd35LocalRoute
import all C16Q3Core
import all C24Q3CoveredCut

namespace Erdos556External.C16TagBound
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u


def needed (odd : Bool) (x y : Option (Fin 5)) : Prop :=
  match x,y with
  | none,none => False
  | none,some a | some a,none => if odd then a=1 ∨ a=3 else a=0 ∨ a=2 ∨ a=4
  | some a,some b => a.val+1=b.val ∨ b.val+1=a.val ∨ (odd=false ∧
      ((a=0 ∧ (b=2 ∨ b=3 ∨ b=4)) ∨ (b=0 ∧ (a=2 ∨ a=3 ∨ a=4)) ∨
       (a=4 ∧ (b=1 ∨ b=2)) ∨ (b=4 ∧ (a=1 ∨ a=2))))
instance (odd : Bool) (x y : Option (Fin 5)) : Decidable (needed odd x y) := by
  cases x <;> cases y <;> unfold needed <;> infer_instance

def reach (odd : Bool) (d : Nat) := if odd then 2≤d ∧ d≤5 else 1≤d ∧ d≤6
instance (odd : Bool) (d : Nat) : Decidable (reach odd d) := by unfold reach;infer_instance

def way (odd : Bool) (h : Fin 5) (d : Nat) : List (Option (Fin 5)) :=
  match odd,h.val,d with
  | true,0,2 => [some 0,some 1,none]
  | true,0,3 => [some 0,some 1,none]
  | true,0,4 => [some 0,some 1,some 2,some 3,none]
  | true,0,5 => [some 0,some 1,some 2,some 3,none]
  | true,4,2 => [some 4,some 3,none]
  | true,4,3 => [some 4,some 3,none]
  | true,4,4 => [some 4,some 3,some 2,some 1,none]
  | true,4,5 => [some 4,some 3,some 2,some 1,none]
  | false,0,1 => [some 0,none]
  | false,0,2 => [some 0,none]
  | false,0,3 => [some 0,some 2,none]
  | false,0,4 => [some 0,some 1,some 2,none]
  | false,0,5 => [some 0,some 1,some 2,some 4,none]
  | false,0,6 => [some 0,some 1,some 2,some 3,some 4,none]
  | false,4,1 => [some 4,none]
  | false,4,2 => [some 4,none]
  | false,4,3 => [some 4,some 0,none]
  | false,4,4 => [some 4,some 0,some 2,none]
  | false,4,5 => [some 4,some 0,some 1,some 2,none]
  | false,4,6 => [some 4,some 1,some 0,some 3,some 2,none]

  | _,_,_ => []

def walk (odd : Bool) (h : Fin 5) (f : Bool) (d : Nat) :=
  if f then way odd h d else (way odd h d).reverse

private theorem route (odd : Bool) (h : Fin 5) (f : Bool) (d : Fin 7)
    (anchor : h=0 ∨ h=4) (hit : reach odd d.val) :
    let R := walk odd h f d.val
    d.val≤R.length ∧ R.length≤d.val+1 ∧
      atIndex none R 0=(if f then some h else none) ∧
      atIndex none R (R.length-1)=(if f then none else some h) ∧
      Chain none R (needed odd) := by
  revert odd h f d anchor hit
  decide +kernel

def tag (odd : Bool) (i j t : Nat) : Nat :=
  if odd then
    if i=0 then
      if t≤1 then 0 else if t≤j then 1 else if t≤j+1 then 2 else 3
    else
      if t+1 < i then 0 else if t ≤ i then 1 else if t ≤ i+1 then 2 else
        if j=13 then 3 else if t≤j then 3 else 0
  else if t=i then 0 else 1

def gap (i j : Nat) := i-j+(j-i)
def budget (odd : Bool) := if odd then 4 else 2

private theorem adjacent (odd : Bool) (i j a b : Nat) (ordered : i+7=j ∨ i+8=j)
    (hi : j≤13) (before : a≤b) (room : b≤13)
    (ax : ¬reach odd (gap i a)) (ay : ¬reach odd (gap j a))
    (bx : ¬reach odd (gap i b)) (byy : ¬reach odd (gap j b))
    (same : tag odd i j a=tag odd i j b) : b≤a+1 := by
  cases odd <;> simp [reach,tag,gap] at *
  · split_ifs at same <;> omega
  · split_ifs at same <;> omega

theorem bounded {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (roof : p≤13)
    (i j : Fin (p+1)) (sep : i.val+7=j.val ∨ i.val+8=j.val)
    (left : G.Adj (P.vertex i) (Q.vertex 0)) (right : G.Adj (Q.vertex 4) (P.vertex j))
    (z : Exterior P Q apart) (odd : Bool)
    (support : if odd then G.Adj z.val.val (Q.vertex 1) ∧ G.Adj z.val.val (Q.vertex 3) else
        G.Adj z.val.val (Q.vertex 0) ∧ G.Adj z.val.val (Q.vertex 2) ∧ G.Adj z.val.val (Q.vertex 4) ∧
        G.Adj (Q.vertex 0) (Q.vertex 2) ∧ G.Adj (Q.vertex 0) (Q.vertex 3) ∧
        G.Adj (Q.vertex 0) (Q.vertex 4) ∧ G.Adj (Q.vertex 1) (Q.vertex 4) ∧ G.Adj (Q.vertex 2) (Q.vertex 4)) :
    contacts P z.val.val≤budget odd := by
  classical
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have e34 : G.Adj (Q.vertex 3) (Q.vertex 4) := Q.step 3
  have physical (x y : Option (Fin 5)) (e : needed odd x y) : G.Adj (label x) (label y) := by
    cases odd
    · obtain ⟨a,b,c,d,e03,f,g,h⟩ := support
      fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e34 | exact e34.symm | exact a | exact a.symm | exact b | exact b.symm | exact c | exact c.symm | exact d | exact d.symm | exact e03 | exact e03.symm | exact f | exact f.symm | exact g | exact g.symm | exact h | exact h.symm | (exfalso;revert e; decide +kernel))
    obtain ⟨a,b⟩ := support
    fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e34 | exact e34.symm | exact a | exact a.symm | exact b | exact b.symm | (exfalso;revert e; decide +kernel))
  let C := {t : Fin (p+1) // G.Adj z.val.val (P.vertex t)}
  have avoid (h : Fin 5) (anchor : h=0 ∨ h=4) (x : Fin (p+1))
      (link : G.Adj (P.vertex x) (Q.vertex h)) (t : C) : ¬reach odd (gap x.val t.val.val) := by
    intro hit
    have range : 0<gap x.val t.val.val ∧ gap x.val t.val.val≤6 := by
      unfold reach at hit; split at hit <;> omega
    have blocked (f : Bool) (a b : Fin (p+1)) (order : a.val<b.val)
        (eq : b.val-a.val=gap x.val t.val.val)
        (first : G.Adj (P.vertex a) (label (if f then some h else none)))
        (last : G.Adj (label (if f then none else some h)) (P.vertex b)) : False := by
      let d := b.val-a.val
      let R := walk odd h f d
      have ok : reach odd d := by dsimp [d];rwa [eq]
      obtain ⟨low,high,firstTag,lastTag,chain⟩ := route odd h f ⟨d,by omega⟩ anchor ok
      change d≤R.length at low
      change R.length≤d+1 at high
      let n := R.length-1
      have size : R.length=n+1 := by omega
      obtain ⟨U,tags⟩ := carrier G label once none R (needed odd) chain physical n size
      have fresh (x : Fin (p+1)) (y : Fin (n+1)) : P.vertex x≠U.vertex y := by
        rw [tags];exact safe _ _
      have aTag : U.vertex ⟨0,by omega⟩=label (if f then some h else none) := by
        rw [tags];exact congrArg _ firstTag
      have bTag : U.vertex ⟨n,by omega⟩=label (if f then none else some h) := by
        rw [tags];exact congrArg _ lastTag
      exact standard (bridge_detour P U fresh a b (by omega) (by omega) (by omega) (by rwa [aTag]) (by rwa [bTag]))
    unfold gap at range
    by_cases h : x.val<t.val.val
    · exact blocked true x t.val h (by unfold gap;omega) link t.property
    exact blocked false t.val x (by omega) (by unfold gap;omega) t.property.symm link.symm
  let enc (a : C) : Fin (budget odd) := ⟨tag odd i.val j.val a.val.val,by
    cases odd <;> simp only [tag,budget,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> decide⟩
  have noStep (a b : C) (next : a.val.val+1=b.val.val) : False := by
    let T : Path G.Adj 1 := ⟨fun _=>z.val.val,fun _ _ _=>Subsingleton.elim _ _,fun k=>Fin.elim0 k⟩
    exact standard (bridge_detour P (r:=0) T (fun s _=>z.val.property s) a.val b.val
      (by omega) (by omega) (by omega) a.property.symm b.property)
  have sameOrder (a b : C) (eq : enc a=enc b) (order : a.val.val≤b.val.val) : a=b := by
    have near := adjacent odd i.val j.val a.val.val b.val.val sep (by omega) order (by omega)
      (avoid 0 (.inl rfl) i left a) (avoid 4 (.inr rfl) j right.symm a)
      (avoid 0 (.inl rfl) i left b) (avoid 4 (.inr rfl) j right.symm b) (congrArg Fin.val eq)
    have miss : a.val.val+1≠b.val.val := noStep a b
    exact Subtype.ext (Fin.ext (by omega))
  have inj : Function.Injective enc := by
    intro a b eq
    by_cases order : a.val.val≤b.val.val
    · exact sameOrder a b eq order
    exact (sameOrder b a eq.symm (by omega)).symm
  exact (Fintype.card_le_of_injective enc inj).trans_eq (Fintype.card_fin _)
#print axioms bounded
end Erdos556External.C16TagBound
