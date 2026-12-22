module
import all C16Shift
namespace Erdos556External.C16Attach
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C16Shift C28LongReroute C28LongChordRoute
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
universe u

def distinguished {q : Nat} (a b : Index q) : Prop :=
  (q=5 ∧ a.val=0 ∧ b.val=1) ∨
  (q=6 ∧ ((a.val=1 ∧ b.val=4) ∨ (a.val=2 ∧ b.val=4) ∨ (a.val=2 ∧ b.val=5)))

instance {q : Nat} (a b : Index q) : Decidable (distinguished a b) := by
  unfold distinguished
  infer_instance

def pairs {q : Nat} (t : Fin 2) (x i : Index q) : Prop :=
  if t.val=0 then x=0 ∨ x=Fin.last q else x=i

instance {q : Nat} (t : Fin 2) (x i : Index q) : Decidable (pairs t x i) := by
  unfold pairs
  split <;> infer_instance

def allowed {q : Nat} (i a b : Index q) : Slot q 2 → Slot q 2 → Prop
  | .inl x,.inl y => x.val+1=y.val ∨ y.val+1=x.val ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)
  | .inl x,.inr t => pairs t x i
  | .inr t,.inl x => pairs t x i
  | .inr t,.inr u => t≠u

instance {q : Nat} (i a b : Index q) (x y : Slot q 2) : Decidable (allowed i a b x y) := by
  rcases x with _|_ <;> rcases y with _|_ <;> unfold allowed <;> infer_instance

def plan {q : Nat} (i a b : Index q) : Nat × Nat :=
  match 1000*q+100*i.val+10*a.val+b.val with
  | 5101 => (2,1412568928)
  | 5201 => (1,88287072)
  | 5301 => (1,90649104)
  | 5401 => (2,1450455568)
  | 6114 => (2,27182372976)
  | 6124 => (2,27182372976)
  | 6125 => (2,27182372976)
  | 6214 => (1,1698900080)
  | 6224 => (1,1698900080)
  | 6225 => (1,1698900080)
  | 6314 => (2,27180284016)
  | 6324 => (1,1698838640)
  | 6325 => (2,27786498576)
  | 6414 => (1,1736716816)
  | 6424 => (1,1736716816)
  | 6425 => (1,1736716816)
  | 6514 => (2,27788587536)
  | 6524 => (2,27788587536)
  | 6525 => (2,27788587536)
  | _ => (0,0)

def Good {q : Nat} (i a b : Index q) (d bits : Nat) : Prop :=
  1≤d ∧ d≤2 ∧ Function.Injective (fun j : Fin (q+d+1)=>orderSlot q 2 bits j.val) ∧
  orderSlot q 2 bits 0=.inl 0 ∧ orderSlot q 2 bits (q+d)=.inl (Fin.last q) ∧
  ∀ j : Fin (q+d),allowed i a b (orderSlot q 2 bits j.val) (orderSlot q 2 bits (j.val+1))

instance {q : Nat} (i a b : Index q) (d bits : Nat) : Decidable (Good i a b d bits) := by
  unfold Good Function.Injective
  infer_instance

private theorem verified {q : Nat} (i a b : Index q) (first : 0 < i.val)
    (last : i.val<q) (use : distinguished a b) :
    Good i a b (plan i a b).1 (plan i a b).2 := by
  have cases : q=5 ∨ q=6 := use.imp (fun h=>h.1) (fun h=>h.1)
  rcases cases with rfl|rfl <;> revert i a b <;> decide +kernel

theorem separate {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (z y : Exterior P Q apart) (pure : C16Shift.Pure z)
    (i a b : Index q) (start : 0 < i.val) (finish : i.val<q)
    (shape : distinguished a b) (chord : G.Adj (Q.vertex a) (Q.vertex b))
    (incident : G.Adj (Q.vertex i) y.val.val) (adj : G.Adj z.val.val y.val.val) : False := by
  let fresh := duo z.val.val y.val.val
  have once : Function.Injective fresh := by
    intro x y' eq
    have e : z.val.val≠y.val.val := fun same=>G.irrefl (same ▸ adj)
    have h := x.isLt
    have h' := y'.isLt
    unfold fresh duo at eq
    split_ifs at eq <;> first | exact (e eq).elim | exact (e eq.symm).elim | exact Fin.ext (by omega)
  have inside (i j) : P.vertex i≠fresh j := by
    unfold fresh duo
    split
    · exact z.val.property i
    exact y.val.property i
  have outside (i j) : Q.vertex i≠fresh j := by
    unfold fresh duo
    split
    · exact C16Rows.distinct z i
    exact C16Rows.distinct y i
  have one (t : Fin 2) (x : Index q) (ok : pairs t x i) : G.Adj (Q.vertex x) (fresh t) := by
    unfold pairs at ok
    unfold fresh duo
    by_cases first : t.val=0
    · rw [ite_eq_left first] at ok ⊢
      rcases ok with rfl|rfl
      · exact pure.1
      exact pure.2.1
    rw [ite_eq_right first] at ok ⊢
    rw [ok]
    exact incident
  have known (x y' : Slot q 2) (ok : allowed i a b x y') :
      G.Adj (project Q.vertex fresh x) (project Q.vertex fresh y') := by
    rcases x with x|t <;> rcases y' with r|u
    · rcases ok with up|down|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact C16Rows.forward Q x r up
      · exact (C16Rows.forward Q r x down).symm
      · exact chord
      exact chord.symm
    · exact one _ _ ok
    · exact (one _ _ ok).symm
    change t≠u at ok
    change G.Adj (fresh t) (fresh u)
    unfold fresh duo
    have := t.isLt
    have := u.isLt
    split_ifs <;> first | exact adj | exact adj.symm | exact (ok (Fin.ext (by omega))).elim
  let d := (plan i a b).1
  let bits := (plan i a b).2
  obtain ⟨lo,hi,injective,left,right,edges⟩ := verified i a b start finish shape
  let order : Order q 2 d := ⟨fun j=>orderSlot q 2 bits j.val,injective,left,right⟩
  exact detour (extension_of_order G P Q apart fresh once inside outside lo hi order
    (fun j=>known _ _ (edges j)))

#print axioms separate
end Erdos556External.C16Attach
