module
import all C8LastPentagon
import all RamseyC9.BrandtNine

/-! Christian Hissibini, private. A numerical profile for the contacts
of vertices outside a longest cycle. -/
namespace Erdos556External.C8ExteriorProfile
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def compatible (m a b : Nat) : Bool :=
  decide (2*a+b≤m ∧ a+2*b≤m)

theorem symmetric (m a b : Nat) : compatible m a b=compatible m b a := by
  unfold compatible
  have eq : (2*a+b≤m ∧ a+2*b≤m) ↔ (2*b+a≤m ∧ b+2*a≤m) := by omega
  simp only [eq]

def edgeBudget (m : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => xs.countP (compatible m a)+edgeBudget m xs

def total (m : Nat) (xs : List Nat) : Nat := xs.sum+edgeBudget m xs

theorem edge_budget_perm (m : Nat) {xs ys : List Nat} (swap : xs.Perm ys) :
    edgeBudget m xs=edgeBudget m ys := by
  induction swap with
  | nil => rfl
  | cons a h ih => simp only [edgeBudget,ih,h.countP_eq]
  | swap a b rest =>
    simp only [edgeBudget,List.countP_cons]
    rw [symmetric m a b]
    omega
  | trans a b ha hb => exact ha.trans hb

theorem counted {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (long : 3≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (xs : List (Fin n))
    (outside : ∀ x∈xs,∀ i,x≠f i) :
    G.edgeCountIn xs≤edgeBudget m (xs.map (G.neighbourCountOn f)) := by
  classical
  induction xs with
  | nil => simp [Graph.edgeCountIn,edgeBudget]
  | cons x rest ih =>
    have xOut := outside x (by simp)
    have restOut (v : Fin n) (h : v∈rest) := outside v (List.mem_cons_of_mem _ h)
    have restBound := ih restOut
    have row : G.degreeIn rest x≤
        (rest.map (G.neighbourCountOn f)).countP (compatible m (G.neighbourCountOn f x)) := by
      simp only [List.countP_map]
      apply List.countP_mono_left
      intro y mem edge
      have adj : G.Adj x y := of_decide_eq_true edge
      have c₁ := G.adjacent_exterior_contacts_bound f long once rim longest x y xOut
        (restOut y mem) adj
      have c₂ := G.adjacent_exterior_contacts_bound f long once rim longest y x
        (restOut y mem) xOut (G.symmetric adj)
      exact decide_eq_true ⟨c₁,by omega⟩
    change G.degreeIn rest x+G.edgeCountIn rest ≤
      (rest.map (G.neighbourCountOn f)).countP (compatible m (G.neighbourCountOn f x))+
        edgeBudget m (rest.map (G.neighbourCountOn f))
    omega

private def asc (a b : Nat) : Bool := decide (a≤b)

def normal (xs : List Nat) : List Nat := xs.mergeSort asc

theorem normal_perm (xs : List Nat) : (normal xs).Perm xs := List.mergeSort_perm xs asc

private theorem sorted (xs : List Nat) : (normal xs).Pairwise (·≤·) := by
  have paired := List.pairwise_mergeSort (le:=asc)
    (by intro a b c; simp only [asc,decide_eq_true_eq];omega)
    (by intro a b; simpa [asc] using Nat.le_total a b) xs
  simpa only [normal,asc,decide_eq_true_eq] using paired

def catalogue (cap : Nat) : Nat → Nat → List (List Nat)
  | 0,_ => [[]]
  | r+1,minEntry =>
    ((List.range (cap+1)).filter (fun x=>decide (minEntry≤x))).flatMap
      (fun x=>(catalogue cap r x).map (fun row=>x::row))

private theorem covers (cap : Nat) (xs : List Nat) (low : Nat)
    (inBand : ∀ a∈xs,low≤a ∧ a≤cap) (order : xs.Pairwise (·≤·)) :
    xs∈catalogue cap xs.length low := by
  induction xs generalizing low with
  | nil => simp [catalogue]
  | cons a rest ih =>
    change a::rest ∈ ((List.range (cap+1)).filter (fun x=>decide (low≤x))).flatMap
      (fun x=>(catalogue cap rest.length x).map (fun row=>x::row))
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have here := inBand a (by simp)
    exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true here.1⟩,List.mem_map.mpr
      ⟨rest,ih a (fun b mem=>⟨first b mem,(inBand b (List.mem_cons_of_mem _ mem)).2⟩) tail,rfl⟩⟩

theorem profile (cap : Nat) (xs : List Nat) (limit : ∀ a∈xs,a≤cap) :
    normal xs∈catalogue cap xs.length 0 := by
  have member := covers cap (normal xs) 0
    (fun a h=>⟨Nat.zero_le _,limit a ((normal_perm xs).mem_iff.mp h)⟩) (sorted xs)
  simpa only [(normal_perm xs).length_eq] using member

theorem total_eq (m : Nat) (xs : List Nat) : total m (normal xs)=total m xs := by
  rw [total,total,(normal_perm xs).sum_eq,edge_budget_perm m (normal_perm xs)]

#print axioms counted
end Erdos556External.C8ExteriorProfile
