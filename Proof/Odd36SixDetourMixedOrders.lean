module
import all Odd37MixedOrders

namespace Erdos556External.Odd36SixDetourMixedOrders

open Odd37MixedOrders (rowIndex)

set_option autoImplicit false
set_option maxRecDepth 32768

def code (i : Fin 9) : Fin 10 × Fin 10 :=
  ([(1,4),(1,6),(2,0),(2,4),(2,5),(2,6),(8,4),(8,5),(8,6)] : List (Fin 10 × Fin 10))[i.val]?.getD (0,0)

def oneWay (M : Finset (Fin 9)) (hit : List (Fin 4)) (x y : Fin 10) : Prop :=
  (x.val+1=y.val ∧ y.val<7) ∨
  (x=7 ∧ y.val<7 ∧ y.val%2=0) ∨
  (x=8 ∧ (y=0 ∨ y=2)) ∨
  (∃ i : Fin 9, i∈M ∧ code i=(x,y)) ∨
  (x=9 ∧ ∃ i : Fin 4, i∈hit ∧ y=rowIndex i)

def permitted (M : Finset (Fin 9)) (hit : List (Fin 4)) (x y : Fin 10) : Prop :=
  oneWay M hit x y ∨ oneWay M hit y x

private instance (M : Finset (Fin 9)) (hit : List (Fin 4)) (x y : Fin 10) :
    Decidable (permitted M hit x y) := by unfold permitted oneWay; infer_instance

def atIndex (xs : List (Fin 10)) (i : Nat) : Fin 10 := xs[i]?.getD 0

def Fits (M : Finset (Fin 9)) (hit : List (Fin 4)) (xs : List (Fin 10)) : Prop :=
  (xs.length=8 ∨ xs.length=9) ∧ xs.Nodup ∧ atIndex xs 0=0 ∧
    atIndex xs (xs.length-1)=6 ∧
    ∀ i : Fin (xs.length-1),permitted M hit (atIndex xs i.val) (atIndex xs (i.val+1))

private instance (M : Finset (Fin 9)) (hit : List (Fin 4)) (xs : List (Fin 10)) :
    Decidable (Fits M hit xs) := by unfold Fits; infer_instance

private structure Record where
  mask : Finset (Fin 9)
  direct : List (Fin 10)
  gain : List ((Fin 4×Fin 4)×List (Fin 10))

private def catalog : List Record := [
  ⟨{0,1,2,3,4,5},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,4,2,8,9,7,6])]⟩,
  ⟨{0,1,2,3,4,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,2,3,9,8,4,1,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{0,1,2,3,4,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,1,2,3,4,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩,
  ⟨{0,1,2,3,5,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{0,1,2,3,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,1,2,3,5,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩,
  ⟨{0,1,2,4,5,6},[],[
    ((0,1),[0,1,9,3,4,5,2,6]),
    ((0,2),[0,1,9,7,4,3,2,6]),
    ((0,3),[0,1,9,8,4,3,2,6]),
    ((1,2),[0,1,4,3,9,7,2,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,4,7,9,8,2,6])]⟩,
  ⟨{0,1,2,4,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,1,2,4,5,8},[],[
    ((0,1),[0,1,9,3,4,5,2,6]),
    ((0,2),[0,1,9,7,4,3,2,6]),
    ((0,3),[0,2,3,4,1,9,8,6]),
    ((1,2),[0,1,4,3,9,7,2,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,4,7,9,8,2,6])]⟩,
  ⟨{0,1,3,4,5,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{0,1,3,4,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,1,3,4,5,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩,
  ⟨{0,2,3,4,5,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{0,2,3,4,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,2,3,4,5,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩,
  ⟨{1,2,3,4,5,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,2,3,9,8,4,5,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{1,2,3,4,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{1,2,3,4,5,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩,
  ⟨{0,1,2,3,4,5,6},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,4,3,9,8,2,6]),
    ((2,3),[0,1,2,4,8,9,7,6])]⟩,
  ⟨{0,1,2,3,4,5,7},[0,1,2,8,5,4,7,6],[]⟩,
  ⟨{0,1,2,3,4,5,8},[],[
    ((0,1),[0,1,9,3,2,4,5,6]),
    ((0,2),[0,1,9,7,2,4,5,6]),
    ((0,3),[0,1,9,8,2,4,5,6]),
    ((1,2),[0,1,2,4,3,9,7,6]),
    ((1,3),[0,1,2,4,3,9,8,6]),
    ((2,3),[0,1,2,4,7,9,8,6])]⟩]

private def profiles : List (Finset (Fin 9)) := catalog.map Record.mask

private def base : Finset (Fin 9) := {0,1,2,3,4,5}

private def top : Finset (Fin 9) := {6,7,8}

private theorem base_mem (i : Fin 9) : i∈base ↔ i.val<6 := by revert i; decide +kernel

private theorem top_mem (i : Fin 9) : i∈top ↔ 6 ≤ i.val := by revert i; decide +kernel

private theorem noExtra : base∈profiles := by decide +kernel

private theorem oneExtra : ∀ e ∈ top, insert e base∈profiles := by decide +kernel

private theorem oneMissing : ∀ d ∈ base, ∀ e ∈ top, insert e (base.erase d)∈profiles := by decide +kernel

private theorem covers (M : Finset (Fin 9)) (enough : 6≤M.card)
    (last : (M.filter (fun i : Fin 9 => 6 ≤ i.val)).card≤1) : M∈profiles := by
  let B := M.filter (fun i : Fin 9 => i.val<6)
  let T := M.filter (fun i : Fin 9 => 6 ≤ i.val)
  have subB : B⊆base := fun i hi=>(base_mem i).2 (Finset.mem_filter.mp hi).2
  have subT : T⊆top := fun i hi=>(top_mem i).2 (Finset.mem_filter.mp hi).2
  have merge : B∪T=M := by
    ext i
    by_cases high : 6 ≤ i.val
    · have low : ¬ i.val<6 := by omega
      simp [B,T,high,low]
    have low : i.val<6 := by omega
    simp [B,T,high,low]
  have disjoint : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro i low high
    have hl := (Finset.mem_filter.mp low).2
    have ht := (Finset.mem_filter.mp high).2
    omega
  have sum := Finset.card_union_of_disjoint disjoint
  rw [merge] at sum
  have max := Finset.card_le_card subB
  have sizeBase : base.card=6 := by decide +kernel
  have sizeTop : T.card≤1 := last
  by_cases all : B.card=6
  · have eq : B=base := Finset.eq_of_subset_of_card_le subB (by omega)
    by_cases empty : T.card=0
    · rw [Finset.card_eq_zero.mp empty,eq,Finset.union_empty] at merge
      exact merge ▸ noExtra
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
    have mem : i∈T := hi.symm ▸ Finset.mem_singleton_self i
    rw [hi,eq,Finset.union_comm,Finset.singleton_union] at merge
    exact merge ▸ oneExtra i (subT mem)
  have missing : ¬ base⊆B := fun incl=>all (by have low:=Finset.card_le_card incl; omega)
  have out : ∃ d∈base, d∉B := by
    by_contra! none
    exact missing none
  obtain ⟨d,hd,absent⟩ := out
  have keep : B⊆base.erase d := fun i hi=>Finset.mem_erase.mpr
    ⟨fun same=>absent (same ▸ hi),subB hi⟩
  have sizeDel := Finset.card_erase_of_mem hd
  have eq : B=base.erase d := Finset.eq_of_subset_of_card_le keep (by omega)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
  have mem : i∈T := hi.symm ▸ Finset.mem_singleton_self i
  rw [hi,eq,Finset.union_comm,Finset.singleton_union] at merge
  exact merge ▸ oneMissing d hd i (subT mem)

private def admissible (D : Record) : Prop :=
  Fits D.mask [] D.direct ∨
    ∀ r s : Fin 4, r<s → Fits D.mask [r,s] ((D.gain.lookup (r,s)).getD [])

private instance (D : Record) : Decidable (admissible D) := by unfold admissible; infer_instance

private theorem checked : ∀ D∈catalog, admissible D := by decide +kernel

theorem choose (M : Finset (Fin 9)) (enough : 6≤M.card)
    (last : (M.filter (fun i : Fin 9 => 6 ≤ i.val)).card≤1) :
    (∃ xs, Fits M [] xs) ∨ ∀ r s : Fin 4, r<s → ∃ xs, Fits M [r,s] xs := by
  obtain ⟨D,inTable,same⟩ := List.mem_map.mp (covers M enough last)
  rcases checked D inTable with direct|gain
  · exact .inl ⟨D.direct,same ▸ direct⟩
  exact .inr (fun r s order=>⟨(D.gain.lookup (r,s)).getD [],same ▸ gain r s order⟩)

#print axioms choose
end Erdos556External.Odd36SixDetourMixedOrders
