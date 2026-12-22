module
public meta import Lean.PrivateName
import all C8AnchorProfile

/-! Christian Hissibini, private. Enumerate only partial rows that still
satisfy the pairwise attachment constraints. -/
namespace Erdos556External.C8FastRimProfiles
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "fastAnchorProfile%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8AnchorProfile h.getId))

def gap {m : Nat} (a b : Fin m) : Bool :=
  (fastAnchorProfile% Erdos556External.C8AnchorProfile.separated) a b

def admissible {m : Nat} (a b : Fin m) : Bool := decide (a<b) && gap a b

def patterns {m : Nat} : Nat → List (Fin m) → List (List (Fin m))
  | 0,_ => [[]]
  | k+1,listed => listed.flatMap (fun a=>
      (patterns k (listed.filter (admissible a))).map (fun tail=>a::tail))

def normalized (m k : Nat) : List (List (Fin m)) :=
  ((List.finRange m).take 1).flatMap (fun a=>
    (patterns (k-1) ((List.finRange m).filter (admissible a))).map (fun tail=>a::tail))

theorem full {m : Nat} (xs : List (Fin m)) (listed : List (Fin m))
    (sub : xs⊆listed) (order : xs.Pairwise (fun a b=>admissible a b=true)) :
    xs∈patterns xs.length listed := by
  induction xs generalizing listed with
  | nil => simp [patterns]
  | cons a rest ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have subtail : rest⊆listed.filter (admissible a) := fun v mem=>
      List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ mem),first _ mem⟩
    exact List.mem_flatMap.mpr ⟨a,sub (by simp),List.mem_map.mpr
      ⟨rest,ih (listed.filter (admissible a)) subtail tail,rfl⟩⟩

private theorem ordered {m : Nat} (k lo : Nat) (xs : List (Fin m))
    (mem : xs∈C8AnchorProfile.increasing m k lo) :
    xs.length=k ∧ (∀ v∈xs,lo≤v.val) ∧ xs.Pairwise (· < ·) := by
  induction k generalizing lo xs with
  | zero =>
    have eq : xs=[] := by simpa [C8AnchorProfile.increasing] using mem
    simp [eq]
  | succ k ih =>
    change xs ∈ ((List.finRange m).filter (fun v=>decide (lo≤v.val))).flatMap
      (fun v=>(C8AnchorProfile.increasing m k (v.val+1)).map (fun tail=>v::tail)) at mem
    obtain ⟨a,listed,more⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,tFound,rfl⟩ := List.mem_map.mp more
    obtain ⟨size,lower,sorted⟩ := ih (a.val+1) tail tFound
    have side : lo≤a.val := of_decide_eq_true (List.mem_filter.mp listed).2
    exact ⟨by simp [size],fun v vm=>by
      rcases List.mem_cons.mp vm with rfl|inner
      · exact side
      have h := lower _ inner
      omega,
      List.pairwise_cons.mpr ⟨fun b bm=>lower _ bm,sorted⟩⟩

theorem covers (m k : Nat) : C8AnchorProfile.normalized m k⊆normalized m k := by
  intro xs mem
  obtain ⟨seen,far⟩ := List.mem_filter.mp mem
  obtain ⟨a,atZero,more⟩ := List.mem_flatMap.mp seen
  obtain ⟨tail,inside,rfl⟩ := List.mem_map.mp more
  have zeroVal : a.val=0 := by
    have zeroMem := List.mem_take_iff_getElem.mp atZero
    obtain ⟨i,less,eq⟩ := zeroMem
    have i0 : i=0 := by omega
    subst i
    simpa only [List.getElem_finRange,Fin.val_cast] using congrArg Fin.val eq.symm
  obtain ⟨size,lower,sort⟩ := ordered (k-1) 1 tail inside
  obtain ⟨first,other⟩ := List.pairwise_cons.mp (of_decide_eq_true far)
  have fit : tail⊆(List.finRange m).filter (admissible a) := by
    intro i im
    have precedes : a < i := by
      have h := lower i im
      change a.val < i.val
      omega
    exact List.mem_filter.mpr ⟨List.mem_finRange i,by simp [admissible,gap,precedes,first i im]⟩
  have compatible : tail.Pairwise (fun a b=>admissible a b=true) :=
    (sort.and other).imp (fun h=>by simp [admissible,gap,h.1,h.2])
  have subfound := full tail _ fit compatible
  rw [size] at subfound
  exact List.mem_flatMap.mpr ⟨a,atZero,List.mem_map.mpr ⟨tail,subfound,rfl⟩⟩

#print axioms covers
end Erdos556External.C8FastRimProfiles
