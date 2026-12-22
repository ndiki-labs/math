module
import all Odd32FanPairBudget

namespace Erdos556External.C22Q7BlockTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Label := Fin 4 × Fin 6

def arm (a b : Fin 4) : Prop :=
  (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2)

def allowedTwo (mirror : Bool) (a b : Fin 4) : Prop :=
  (a=0 ∧ b=3) ∨ (a=3 ∧ b=0)

def Forbidden (mirror : Bool) (a b : Fin 4) (gap : Nat) : Prop :=
  (gap=1 ∧ (a=b ∨ arm a b)) ∨
    (gap=2 ∧ a≠b ∧ ¬allowedTwo mirror a b) ∨
    (3≤gap ∧ gap≤5 ∧ a≠b)

instance (mirror : Bool) (a b : Fin 4) (gap : Nat) :
    Decidable (Forbidden mirror a b gap) := by
  unfold Forbidden arm allowedTwo
  infer_instance

def near (mirror : Bool) (a b : Label) : Bool :=
  let gap := (a.2.val-b.2.val)+(b.2.val-a.2.val)
  decide (¬Forbidden mirror a.1 b.1 gap)

private def labels : List Label :=
  (List.finRange 4).flatMap (fun a=>(List.finRange 6).map (fun j=>(a,j)))

private def canChoose (mirror : Bool) : Nat → List Label → Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose mirror k (L.filter (fun b=>decide (a≠b) && near mirror a b)))

private theorem choose_of_list (mirror : Bool) (D L : List Label)
    (subset : ∀ a∈D,a∈L) (all : D.Pairwise (fun a b=>a≠b ∧ near mirror a b=true)) :
    canChoose mirror D.length L=true := by
  induction D generalizing L with
  | nil => rfl
  | cons a rest ih =>
    unfold List.length canChoose
    apply List.any_eq_true.mpr
    refine ⟨a,subset a (by simp),?_⟩
    have pair := List.pairwise_cons.mp all
    apply ih _ ?_ pair.2
    intro b hb
    exact List.mem_filter.mpr ⟨subset b (by simp [hb]),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (pair.1 b hb).1,(pair.1 b hb).2⟩⟩

private theorem table (mirror : Bool) : canChoose mirror 5 labels=false := by
  cases mirror <;> decide +kernel

theorem bound (mirror : Bool) (D : Finset Label) (pair : ∀ a∈D,∀ b∈D,a≠b → near mirror a b=true) : D.card≤4 := by
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=5) (s:=D) (by omega : 5≤D.card)
  have all : F.toList.Pairwise (fun a b=>a≠b ∧ near mirror a b=true) :=
    (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      (fun ha hb ne=>⟨ne,pair _ (sub (Finset.mem_toList.mp ha)) _ (sub (Finset.mem_toList.mp hb)) ne⟩)
  have covers (a : Label) : a∈labels := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have yes := choose_of_list mirror F.toList labels (fun a _=>covers a) all
  rw [Finset.length_toList,count,table mirror] at yes
  contradiction

#print axioms bound
end Erdos556External.C22Q7BlockTable
