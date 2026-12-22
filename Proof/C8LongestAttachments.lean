module
import all C8RimCover

/-! Christian Hissibini, private. Two orders require using both excluded
attachment distances on a longest cycle, rather than just consecutiveness. -/
namespace Erdos556External.C8LongestAttachments
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
universe u

private theorem distinctStep {m : Nat} (i : Fin m) {d : Nat} (pos : 0<d) (hi : d<m) :
    i≠cycleStep i d := by
  intro eq
  have z : cycleStep i 0=i := Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt i.isLt])
  have r : cycleStep i (⟨0,by omega⟩ : Fin m).val=cycleStep i (⟨d,hi⟩ : Fin m).val :=
    z.trans eq
  have diff := congrArg Fin.val (cycleRotation_injective i r)
  change 0=d at diff
  omega

private theorem noConsecutive {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 2≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) {v : Fin n} (fresh : ∀ i,v≠f i)
    (i : Fin m) (a : G.Adj v (f i)) (b : G.Adj v (f (cycleStep i 1))) : False := by
  obtain ⟨P,away⟩ := G.attach_exterior_path f once (distinctStep i (by decide) (by omega))
    (Graph.SimplePath.single G v) (fun _=>fresh) (G.symmetric a) b
  have cap := G.longestCycle_ear_bound f once rim longest i 1 (by decide) (by omega)
    (by decide : 0<0+2) P away
  omega

private theorem noSix {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 7≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (absent : ¬ContainsExact G 8) {v : Fin n} (fresh : ∀ i,v≠f i)
    (i : Fin m) (a : G.Adj v (f i)) (b : G.Adj v (f (cycleStep i 6))) : False := by
  let P := G.path_along_cycle f once rim i (l:=6) (by omega)
  obtain ⟨Q,away⟩ := G.attach_exterior_path f once (distinctStep i (by decide) (by omega)).symm
    (Graph.SimplePath.single G v) (fun _=>fresh) (G.symmetric b) a
  apply absent
  apply (Graph.cycle_of_two_paths P Q (by decide) (by decide))
  intro j k jEarly kEarly meet
  by_cases zero : k.val=0
  · have first : Q.vertex k=f (cycleStep i 6) := (congrArg Q.vertex (Fin.ext zero)).trans Q.first
    have exactLast := meet.trans (first.trans P.last.symm)
    have eq := congrArg Fin.val (P.injective exactLast)
    change j.val=6 at eq
    omega
  have bad := away k (by omega) kEarly (cycleStep i j.val)
  exact bad meet.symm

private def possible {α : Type u} (ok : α → α → Bool) : Nat → List α → Nat → Bool
  | _,_,0 => true
  | 0,_,_+1 => false
  | _,[],_+1 => false
  | fuel+1,x::rest,want+1 =>
    possible ok fuel rest (want+1) || possible ok fuel (rest.filter (ok x)) want

private theorem possible_of_count {α : Type u} (ok : α → α → Bool) (inSet : α → Bool)
    (fuel : Nat) (xs : List α) (want : Nat) (room : xs.length≤fuel) (nd : xs.Nodup)
    (enough : want≤xs.countP inSet)
    (compat : ∀ a ∈ xs,∀ b ∈ xs,a≠b → inSet a=true → inSet b=true → ok a b=true) :
    possible ok fuel xs want=true := by
  induction fuel generalizing xs want with
  | zero =>
    have empty : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have no : want=0 := by simpa using enough
    subst want
    rfl
  | succ fuel earlier =>
    cases want with
    | zero => simp [possible]
    | succ count =>
      cases xs with
      | nil => simp at enough
      | cons x rest =>
        rw [possible,Bool.or_eq_true]
        have roomRest : rest.length≤fuel := by simpa using room
        have sub (ys : List α) (h : ys⊆rest) :
            ∀ a ∈ ys,∀ b ∈ ys,a≠b → inSet a=true → inSet b=true → ok a b=true :=
          fun a ha b hb=>compat a (List.mem_cons_of_mem _ (h ha)) b (List.mem_cons_of_mem _ (h hb))
        by_cases hit : inSet x=true
        · right
          have same : (rest.filter (ok x)).countP inSet=rest.countP inSet := by
            rw [List.countP_filter]
            apply List.countP_congr
            intro y hy
            by_cases inside : inSet y=true
            · have ne : x≠y := fun h=>(List.nodup_cons.mp nd).1 (h.symm ▸ hy)
              simp [inside,compat x (by simp) y (by simp [hy]) ne hit inside]
            · simp [Bool.eq_false_of_not_eq_true inside]
          apply earlier _ _ ((List.length_filter_le _ _).trans roomRest)
          · exact (List.nodup_cons.mp nd).2.filter _
          · rw [same]
            simpa [hit,Nat.succ_eq_add_one] using enough
          exact sub _ (fun _ h=>(List.mem_filter.mp h).1)
        · left
          apply earlier _ _ roomRest
          · exact (List.nodup_cons.mp nd).2
          · simpa [Bool.eq_false_of_not_eq_true hit] using enough
          exact sub _ (fun _ h=>h)

private def compatible {m : Nat} (i j : Fin m) : Bool :=
  !(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i))

private theorem count14 : possible compatible 14 (List.finRange 14) 7=false := by decide +kernel
private theorem count15 : possible compatible 15 (List.finRange 15) 7=false := by decide +kernel

def contactCap (m : Nat) : Nat := if m=14 ∨ m=15 then 6 else m/2

theorem bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (absent : ¬ContainsExact G 8)
    {v : Fin n} (fresh : ∀ i,v≠f i) : G.neighbourCountOn f v≤contactCap m := by
  classical
  by_cases special : m=14 ∨ m=15
  · rw [contactCap,if_pos special,Graph.neighbourCountOn_eq_countP]
    by_contra tooMany
    let inSet : Fin m → Bool := fun i=>decide (G.Adj v (f i))
    have enough : 7≤(List.finRange m).countP inSet := by
      change ¬(List.finRange m).countP inSet≤6 at tooMany
      omega
    have yes := possible_of_count compatible inSet m (List.finRange m) 7 (by simp)
      (List.nodup_finRange _) enough (by
        intro i _ j _ _ paidI paidJ
        have a : G.Adj v (f i) := of_decide_eq_true paidI
        have b : G.Adj v (f j) := of_decide_eq_true paidJ
        simp only [compatible,Bool.not_eq_true',decide_eq_false_iff_not]
        intro conflict
        rcases conflict with adjacent|adjacent|six|six
        · exact noConsecutive G f (by omega) once rim longest fresh i a (adjacent.symm ▸ b)
        · exact noConsecutive G f (by omega) once rim longest fresh j b (adjacent.symm ▸ a)
        · exact noSix G f (by omega) once rim absent fresh i a (six.symm ▸ b)
        exact noSix G f (by omega) once rim absent fresh j b (six.symm ▸ a))
    rcases special with rfl|rfl
    · rw [count14] at yes
      contradiction
    rw [count15] at yes
    contradiction
  rw [contactCap,if_neg special]
  exact G.cycle_contacts_le_half f (by omega) once rim longest fresh

#print axioms bound
end Erdos556External.C8LongestAttachments
