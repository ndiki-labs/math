module
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Sym.Sym2

namespace Erdos556External.Odd39TripleFanOrders

set_option autoImplicit false
set_option maxRecDepth 16384

def code : Nat → Fin 7 × Fin 7
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (0,5)
  | 5 => (0,6)
  | 6 => (1,3)
  | 7 => (1,4)
  | 8 => (1,5)
  | 9 => (1,6)
  | 10 => (2,4)
  | 11 => (2,5)
  | 12 => (2,6)
  | 13 => (3,5)
  | 14 => (3,6)
  | 15 => (4,6)
  | _ => (0,0)

def edge (i : Fin 16) : Sym2 (Fin 7) := s((code i.val).1,(code i.val).2)

theorem edge_injective : Function.Injective edge := by decide +kernel

theorem lookup (i j : Fin 7) (different : i≠j) (gap : i.val+1≠j.val ∧ j.val+1≠i.val) :
    ∃ k : Fin 16, k≠0 ∧ edge k=s(i,j) := by
  have checked : ∀ a b : Fin 7, a≠b → (a.val+1≠b.val ∧ b.val+1≠a.val) →
      ∃ k : Fin 16, k≠0 ∧ edge k=s(a,b) := by decide +kernel
  exact checked i j different gap

def blocked (M : Finset (Fin 16)) (x y : Fin 7) : Prop :=
  ∃ k ∈ M, k≠0 ∧ edge k=s(x,y)

instance (M : Finset (Fin 16)) (x y : Fin 7) : Decidable (blocked M x y) := by
  unfold blocked
  infer_instance

def central (i : Fin 16) : Bool :=
  decide (i≠0 ∧ ((code i.val).1=3 ∨ (code i.val).2=3))

def fewCentral (M : Finset (Fin 16)) : Prop := (M.filter fun i=>central i).card≤1
instance (M : Finset (Fin 16)) : Decidable (fewCentral M) := by unfold fewCentral;infer_instance

def sideClear (M : Finset (Fin 16)) (u v : Fin 7) : Prop :=
  ((u=0 ∧ v=2) → ¬(blocked M 1 3 ∧ blocked M 1 4 ∧ blocked M 1 5)) ∧
    ((u=4 ∧ v=6) → ¬(blocked M 1 5 ∧ blocked M 2 5 ∧ blocked M 3 5))

instance (M : Finset (Fin 16)) (u v : Fin 7) : Decidable (sideClear M u v) := by
  unfold sideClear
  infer_instance

def allowed (M : Finset (Fin 16)) (u v : Fin 7) : Option (Fin 7) → Option (Fin 7) → Prop
  | none, none => False
  | some x, none | none, some x => x=u ∨ x=v
  | some x, some y => ¬blocked M x y

private instance (M : Finset (Fin 16)) (u v : Fin 7) (x y : Option (Fin 7)) :
    Decidable (allowed M u v x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

private def pick (p : List (Option (Fin 7))) (i : Nat) : Option (Fin 7) := p[i]?.getD none

private def fits (M : Finset (Fin 16)) (u v : Fin 7) (p : List (Option (Fin 7))) : Prop :=
  p.length=8 ∧ p.Nodup ∧ pick p 0=some 0 ∧ pick p 7=some 6 ∧
    ∀ i : Fin 7, allowed M u v (pick p i.val) (pick p (i.val+1))

private instance (M : Finset (Fin 16)) (u v : Fin 7) (p : List (Option (Fin 7))) :
    Decidable (fits M u v p) := by unfold fits;infer_instance

private def table : Nat → List (List (Option (Fin 7)))
  | 2 => [[some 0, none, some 2, some 1, some 3, some 4, some 5, some 6], [some 0, none, some 2, some 1, some 4, some 3, some 5, some 6], [some 0, none, some 2, some 1, some 5, some 4, some 3, some 6]]
  | 3 => [[some 0, none, some 3, some 2, some 1, some 4, some 5, some 6], [some 0, none, some 3, some 1, some 2, some 4, some 5, some 6], [some 0, none, some 3, some 2, some 1, some 5, some 4, some 6], [some 0, none, some 3, some 4, some 5, some 2, some 1, some 6]]
  | 10 => [[some 0, some 1, none, some 3, some 2, some 4, some 5, some 6], [some 0, some 2, some 1, none, some 3, some 4, some 5, some 6], [some 0, some 1, none, some 3, some 2, some 5, some 4, some 6], [some 0, some 4, some 5, some 1, none, some 3, some 2, some 6]]
  | 26 => [[some 0, some 1, some 2, some 3, none, some 5, some 4, some 6], [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6], [some 0, some 1, some 4, some 5, none, some 3, some 2, some 6], [some 0, some 4, some 3, none, some 5, some 2, some 1, some 6]]
  | 27 => [[some 0, some 1, some 2, some 5, some 4, some 3, none, some 6], [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6], [some 0, some 2, some 1, some 5, some 4, some 3, none, some 6], [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6]]
  | 34 => [[some 0, some 1, some 2, some 3, some 5, some 4, none, some 6], [some 0, some 1, some 3, some 2, some 5, some 4, none, some 6], [some 0, some 3, some 2, some 1, some 5, some 4, none, some 6]]
  | _ => []

def sameWindow (u v : Fin 7) : Prop :=
  (u=0 ∧ v=2) ∨ (u=0 ∧ v=3) ∨ (u=1 ∧ v=3) ∨
  (u=3 ∧ v=5) ∨ (u=3 ∧ v=6) ∨ (u=4 ∧ v=6)

set_option maxHeartbeats 14000000 in
private theorem checked (u v : Fin 7) (window : sameWindow u v) :
    ∀ a b c : Fin 16, fewCentral {a,b,c} → sideClear {a,b,c} u v →
    (table (u.val*7+v.val)).any (fun p=>decide (fits {a,b,c} u v p))=true := by
  intro a
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 := by omega
  rcases window with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem repeat_to_three (M : Finset (Fin 16)) (size : M.card≤3) :
    ∃ a b c : Fin 16,∀ i : Fin 16,i≠0 → (i∈M ↔ i∈({a,b,c} : Finset (Fin 16))) := by
  have count : M.toList.length≤3 := by simpa using size
  cases record : M.toList with
  | nil =>
    refine ⟨0,0,0,fun i ne=>?_⟩
    rw [←Finset.mem_toList,record]
    simp [ne]
  | cons a xs =>
    cases xs with
    | nil =>
      refine ⟨a,a,a,fun i _=>?_⟩
      rw [←Finset.mem_toList,record]
      simp
    | cons b ys =>
      cases ys with
      | nil =>
        refine ⟨a,b,b,fun i _=>?_⟩
        rw [←Finset.mem_toList,record]
        simp
      | cons c ys =>
        cases ys with
        | nil =>
          refine ⟨a,b,c,fun i _=>?_⟩
          rw [←Finset.mem_toList,record]
          simp
        | cons d zs =>
          rw [record] at count
          simp only [List.length_cons] at count
          omega

private theorem blocked_congr {M N : Finset (Fin 16)}
    (matchMem : ∀ i : Fin 16,i≠0 → (i∈M ↔ i∈N)) (x y : Fin 7) :
    blocked M x y ↔ blocked N x y := by
  constructor
  · rintro ⟨i,member,ne,same⟩
    exact ⟨i,(matchMem i ne).mp member,ne,same⟩
  rintro ⟨i,member,ne,same⟩
  exact ⟨i,(matchMem i ne).mpr member,ne,same⟩

theorem choose (M : Finset (Fin 16)) (small : M.card≤3) (center : fewCentral M)
    (u v : Fin 7) (window : sameWindow u v) (clear : sideClear M u v) :
    ∃ f : Fin 8→Option (Fin 7),Function.Injective f ∧ f 0=some 0 ∧ f 7=some 6 ∧
      ∀ i : Fin 7,allowed M u v (f i.castSucc) (f i.succ) := by
  obtain ⟨a,b,c,agree⟩ := repeat_to_three M small
  let N : Finset (Fin 16) := {a,b,c}
  have filterEq : (M.filter fun i=>central i)=(N.filter fun i=>central i) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases h : central i=true
    · have ne : i≠0 := (of_decide_eq_true h).1
      rw [h,(agree i ne)]
    rw [show central i=false from Bool.eq_false_iff.mpr h]
    simp
  have center' : fewCentral N := by unfold fewCentral at *;rwa [←filterEq]
  have congrBlocks (x y : Fin 7) : blocked M x y ↔ blocked N x y :=
    blocked_congr (M:=M) (N:=N) agree x y
  have clear' : sideClear N u v := by simpa only [sideClear,←congrBlocks] using clear
  obtain ⟨p,_,entry⟩ := List.any_eq_true.mp (checked u v window a b c center' clear')
  obtain ⟨sz,unique,first,last,each⟩ := (of_decide_eq_true entry : fits N u v p)
  let f (i : Fin 8) := pick p i.val
  have injective : Function.Injective f := by
    intro i j equation
    apply Fin.ext
    have iRoom : i.val<p.length := by omega
    have jRoom : j.val<p.length := by omega
    have same : p[i.val]=p[j.val] := by
      simpa only [f,pick,getElem?_pos p i.val iRoom,getElem?_pos p j.val jRoom,Option.getD_some] using equation
    exact unique.eq_of_getElem_eq iRoom jRoom same
  refine ⟨f,injective,first,last,fun i=>?_⟩
  have row := each i
  change allowed N u v (f i.castSucc) (f i.succ) at row
  cases hx : f i.castSucc <;> cases hy : f i.succ <;>
    simpa only [hx,hy,allowed,←congrBlocks] using row

#print axioms choose
end Erdos556External.Odd39TripleFanOrders
