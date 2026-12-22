module
import all Odd32FanPairBudget

namespace Erdos556External.C20PrefixBlockTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

abbrev Label := Fin 5 × Fin 6

def allowed (x y : Fin 5) (gap : Nat) : Prop :=
  (gap=1 → ¬(x=0 ∧ y=4) ∧ ¬(x=2 ∧ y=4)) ∧ (gap=5 → ¬(x=1 ∧ y=3))

def Forbidden (a b : Fin 5) (gap : Nat) : Prop :=
  (gap=1 ∧ a=b) ∨ (1≤gap ∧ gap≤5 ∧ a≠b ∧ allowed (min a b) (max a b) gap)

instance (a b : Fin 5) (gap : Nat) : Decidable (Forbidden a b gap) := by
  unfold Forbidden allowed
  infer_instance

def near (a b : Label) : Bool :=
  let gap := (a.2.val-b.2.val)+(b.2.val-a.2.val)
  decide (¬Forbidden a.1 b.1 gap)

private def labels : List Label :=
  (List.finRange 5).flatMap (fun a=>(List.finRange 6).map (fun j=>(a,j)))

private def canChoose : Nat → List Label → Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose k (L.filter (fun b=>decide (a≠b) && near a b)))

private theorem choose_of_list (D L : List Label)
    (subset : ∀ a∈D,a∈L) (all : D.Pairwise (fun a b=>a≠b ∧ near a b=true)) :
    canChoose D.length L=true := by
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

private theorem table : canChoose 6 labels=false := by
  decide +kernel

theorem bound (D : Finset Label) (pair : ∀ a∈D,∀ b∈D,a≠b → near a b=true) : D.card≤5 := by
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=6) (s:=D) (by omega : 6≤D.card)
  have all : F.toList.Pairwise (fun a b=>a≠b ∧ near a b=true) :=
    (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      (fun ha hb ne=>⟨ne,pair _ (sub (Finset.mem_toList.mp ha)) _ (sub (Finset.mem_toList.mp hb)) ne⟩)
  have covers (a : Label) : a∈labels := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have yes := choose_of_list F.toList labels (fun a _=>covers a) all
  rw [Finset.length_toList,count,table] at yes
  contradiction

#print axioms bound
end Erdos556External.C20PrefixBlockTable
