module
import all C28LongReroute

namespace Erdos556External.C28LongChordRoute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C28LongReroute
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

abbrev Pair (q : Nat) := Fin (q+1)×Fin (q+1)
abbrev Chords (q : Nat) := Fin (q+1)→Fin (q+1)→Bool

def digit (bits i : Nat) : Nat := (bits >>> (4*i)) &&& 15

def orderSlot (q a bits i : Nat) : Slot q a :=
  let encoded : Fin ((q+1)+a) := ⟨digit bits i%((q+1)+a),Nat.mod_lt _ (by omega)⟩
  if h : encoded.val<q+1 then .inl ⟨encoded.val,h⟩
  else .inr ⟨encoded.val-(q+1),by have bound:=encoded.isLt;omega⟩

def duo {A : Type u} (a b : A) (i : Fin 2) : A :=
  if i.val=0 then a else b

def Allowed {q a : Nat} (present : Chords q) (pair : Fin a→Pair q) :
    Slot q a→Slot q a→Prop
  | .inl x,.inl y => present x y=true
  | .inl x,.inr u => x=(pair u).1 ∨ x=(pair u).2
  | .inr u,.inl x => x=(pair u).1 ∨ x=(pair u).2
  | .inr _,.inr _ => False

instance {q a : Nat} (present : Chords q) (pair : Fin a→Pair q) (x y : Slot q a) :
    Decidable (Allowed present pair x y) := by
  rcases x with _|_ <;> rcases y with _|_ <;> unfold Allowed <;> infer_instance

def Valid {q a : Nat} (d bits : Nat) (present : Chords q) (pair : Fin a→Pair q) : Prop :=
  Function.Injective (fun j : Fin (q+d+1)=>orderSlot q a bits j.val) ∧
  orderSlot q a bits 0=.inl 0 ∧ orderSlot q a bits (q+d)=.inl (Fin.last q) ∧
  ∀ j : Fin (q+d),Allowed present pair (orderSlot q a bits j.val) (orderSlot q a bits (j.val+1))

instance {q a : Nat} (d bits : Nat) (present : Chords q) (pair : Fin a→Pair q) :
    Decidable (Valid d bits present pair) := by
  unfold Valid Function.Injective
  infer_instance

theorem extend {V : Type u} {p q a d bits : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (present : Chords q) (correct : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (pair : Fin a→Pair q) (fresh : Fin a→V)
    (once : Function.Injective fresh) (pFree : ∀ i j,P.vertex i≠fresh j)
    (qFree : ∀ i j,Q.vertex i≠fresh j)
    (attach : ∀ i,G.Adj (Q.vertex (pair i).1) (fresh i) ∧ G.Adj (Q.vertex (pair i).2) (fresh i))
    (lower : 1≤d) (upper : d≤2)
    (code : Valid d bits present pair) : OutsideExtension P Q := by
  let O : Order q a d := ⟨fun i=>orderSlot q a bits i.val,code.1,code.2.1,code.2.2.1⟩
  apply extension_of_order G P Q apart fresh once pFree qFree lower upper O
  intro j
  have legal := code.2.2.2 j
  change G.Adj (project Q.vertex fresh (orderSlot q a bits j.val))
    (project Q.vertex fresh (orderSlot q a bits (j.val+1)))
  generalize e : orderSlot q a bits j.val=x at legal ⊢
  generalize f : orderSlot q a bits (j.val+1)=y at legal ⊢
  rcases x with x|x <;> rcases y with y|y
  · exact correct x y legal
  · rcases (show x=(pair y).1 ∨ x=(pair y).2 from legal) with same|same
    · exact same.symm ▸ (attach y).1
    exact same.symm ▸ (attach y).2
  · rcases (show y=(pair x).1 ∨ y=(pair x).2 from legal) with same|same
    · exact same.symm ▸ (attach x).1.symm
    exact same.symm ▸ (attach x).2.symm
  exact False.elim legal

private theorem free_from_Q {V : Type u} {p q : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (z : Exterior P Q apart) (j : Fin (q+1)) : Q.vertex j≠z.val.val :=
  fun e=>z.property j (Subtype.ext e)

theorem excludes_attach {V : Type u} {p q bits : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (present : Chords q) (correct : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (e : Pair q) (code : Valid 1 bits present (fun (_ : Fin 1)=>e)) (absent : ¬OutsideExtension P Q)
    (z : Exterior P Q apart) :
    ¬(G.Adj (Q.vertex e.1) z.val.val ∧ G.Adj (Q.vertex e.2) z.val.val) := by
  intro attach
  apply absent
  exact extend G P Q apart present correct (fun _=>e) (fun _=>z.val.val)
    (fun _ _ _=>Subsingleton.elim _ _) (fun j _=>z.val.property j) (fun j _=>free_from_Q z j)
    (fun _=>attach) (by decide) (by decide) code

theorem clashes {V : Type u} {p q d bits : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (present : Chords q) (correct : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (first last : Pair q) (lower : 1≤d) (upper : d≤2)
    (code : Valid d bits present (duo first last)) (absent : ¬OutsideExtension P Q)
    (z w : Exterior P Q apart)
    (zAttach : G.Adj (Q.vertex first.1) z.val.val ∧ G.Adj (Q.vertex first.2) z.val.val)
    (wAttach : G.Adj (Q.vertex last.1) w.val.val ∧ G.Adj (Q.vertex last.2) w.val.val) :
    z=w := by
  by_contra! different
  apply absent
  let pick : Fin 2→Exterior P Q apart := duo z w
  let fresh : Fin 2→V := fun i=>(pick i).val.val
  have once : Function.Injective fresh := by
    intro i j same
    have actual : pick i=pick j := Subtype.ext (Subtype.ext same)
    fin_cases i <;> fin_cases j <;> simp_all [pick,duo,Ne.symm different]
  apply extend G P Q apart present correct (duo first last) fresh once
    (fun j k=>(pick k).val.property j) (fun j k=>free_from_Q (pick k) j) _ lower upper code
  intro i
  fin_cases i
  · exact zAttach
  exact wAttach

#print axioms extend
#print axioms excludes_attach
#print axioms clashes
end Erdos556External.C28LongChordRoute
