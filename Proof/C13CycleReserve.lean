module
import all C13ShortestOddRim

/-! Christian Hissibini, private. Removing at most two marked vertices
from an actual shortest odd rim leaves an independent set of half its
order rounded down. The two alternate classes relative to the first
mark provide the choice. -/
namespace Erdos556External.C13CycleReserve

open RamseyC12 C12RostaFrame C13ShortestOddRim C12SpokeNormalization
set_option autoImplicit false

private def alternate {k : Nat} (odd : k%2=1) (p : Bool) : Fin (k/2) ↪ Fin k where
  toFun i := ⟨2*i.val+(if p then 2 else 1),by
    have lt := i.isLt
    cases p <;> simp <;> omega⟩
  inj' := by
    intro i j eq
    have vals : 2*i.val+(if p then 2 else 1)=2*j.val+(if p then 2 else 1) :=
      congrArg Fin.val eq
    exact Fin.ext (by omega)

private theorem step_increases {k : Nat} {i j : Fin k} (positive : 0<j.val)
    (next : Erdos556.next i=j) : i.val+1=j.val := by
  have vals : (i.val+1)%k=j.val := congrArg Fin.val next
  by_cases lt : i.val+1<k
  · rwa [Nat.mod_eq_of_lt lt] at vals
  have eq : i.val+1=k := by have := i.isLt;omega
  rw [eq,Nat.mod_self] at vals
  omega

theorem recruit {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (shorter : MissingShorterOdd G k) (marked : Finset (Fin k)) (small : marked.card≤2) :
    ∃ S : Finset (Fin k), S.card=k/2 ∧ Disjoint S marked ∧
      ∀ a∈S,∀ b∈S,G.adj (r.vertices a) (r.vertices b)=false := by
  classical
  have positive : 0<k := by omega
  let start : Fin k := if h : marked.Nonempty then h.choose else ⟨0,positive⟩
  have startInside (h : marked.Nonempty) : start∈marked := by
    simp only [start,dite_eq_left h]
    exact h.choose_spec
  let turn : Fin k ↪ Fin k := ⟨idx start,(idx_bijection start).1⟩
  let S (p : Bool) : Finset (Fin k) := Finset.univ.map ((alternate odd p).trans turn)
  have zero : turn ⟨0,positive⟩=start := by
    apply Fin.ext
    change (start.val+0)%k=start.val
    simp [Nat.mod_eq_of_lt start.isLt]
  have away (p : Bool) : start∉S p := by
    intro yes
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp yes
    have atZero := turn.injective (eq.trans zero.symm)
    have vals := congrArg Fin.val atZero
    change 2*i.val+(if p then 2 else 1)=0 at vals
    cases p <;> simp at vals <;> omega
  have halves : Disjoint (S false) (S true) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,left⟩ := Finset.mem_map.mp hv
    obtain ⟨j,_,right⟩ := Finset.mem_map.mp hw
    have same := turn.injective (left.trans right.symm)
    have vals : 2*i.val+1=2*j.val+2 := congrArg Fin.val same
    omega
  have select : ∃ p,Disjoint (S p) marked := by
    by_cases yes : Disjoint (S false) marked
    · exact ⟨false,yes⟩
    by_cases second : Disjoint (S true) marked
    · exact ⟨true,second⟩
    rw [Finset.disjoint_left] at yes second
    push_neg at yes second
    obtain ⟨a,ha,memA⟩ := yes
    obtain ⟨b,hb,memB⟩ := second
    have ab : a≠b := fun eq=>Finset.disjoint_left.mp halves ha (eq.symm ▸ hb)
    have xa : start≠a := fun eq=>away false (eq.symm ▸ ha)
    have xb : start≠b := fun eq=>away true (eq.symm ▸ hb)
    have all : ({start,a,b} : Finset (Fin k))⊆marked := by
      simp [Finset.insert_subset_iff,startInside ⟨a,memA⟩,memA,memB]
    have count : ({start,a,b} : Finset (Fin k)).card=3 := by simp [xa,xb,ab]
    have large := Finset.card_le_card all
    omega
  obtain ⟨p,free⟩ := select
  refine ⟨S p,by simp [S],free,?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
  have shiftOdd : MissingShorterOdd G k := shorter
  change G.adj ((shifted r start).vertices (alternate odd p i))
    ((shifted r start).vertices (alternate odd p j))=false
  apply chord_absent G (shifted r start) odd shiftOdd
  · intro eq
    have rise := step_increases (j:=alternate odd p j) (by
      change 0<2*j.val+(if p then 2 else 1)
      cases p <;> simp <;> omega) eq
    change 2*i.val+(if p then 2 else 1)+1=2*j.val+(if p then 2 else 1) at rise
    omega
  intro eq
  have rise := step_increases (j:=alternate odd p i) (by
    change 0<2*i.val+(if p then 2 else 1)
    cases p <;> simp <;> omega) eq
  change 2*j.val+(if p then 2 else 1)+1=2*i.val+(if p then 2 else 1) at rise
  omega

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13CycleReserve
