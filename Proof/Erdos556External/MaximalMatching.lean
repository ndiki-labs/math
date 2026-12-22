module
import all Erdos556External.MatchingReturn
import all Erdos556External.MaximalReservePaths

/-! Private #556, Christian Hissibini.
Optimize only the bounded number of disjoint actual edges. Removing the
endpoints of a maximum matching leaves no edge of the specified relation.
This is a structural finite proof, not enumeration of graphs.
-/
namespace Erdos556External.MaximalMatching

open Erdos556 Erdos556Splices DistinctRepresentatives MatchingStitch

def Valid {V : Type u} (edge : V → V → Prop) (pool : List V) (pairs : List (V × V)) : Prop :=
  (endpoints pairs).Nodup ∧ endpoints pairs ⊆ pool ∧ ∀ p ∈ pairs,edge p.1 p.2

theorem maximum {V : Type u} (edge : V → V → Prop) (pool : List V) :
    ∃ pairs,Valid edge pool pairs ∧ ∀ other,Valid edge pool other → other.length ≤ pairs.length := by
  let attainable := fun n => ∃ pairs : List (V × V),Valid edge pool pairs ∧ pairs.length=n
  have zero : attainable 0 := ⟨[],by simp [Valid,endpoints],rfl⟩
  have bounded : ∀ n,attainable n → n ≤ pool.length := by
    intro n hn
    obtain ⟨pairs,valid,size⟩ := hn
    have count := valid.1.length_le_of_subset valid.2.1
    have length := endpoints_length pairs
    omega
  obtain ⟨n,⟨pairs,valid,size⟩,maximal⟩ :=
    MaximalReservePaths.bounded_maximum attainable zero pool.length bounded
  exact ⟨pairs,valid,fun other good => by
    have bound := maximal other.length ⟨other,good,rfl⟩
    omega⟩

theorem truncate {V : Type u} (edge : V → V → Prop) (pool : List V) (pairs : List (V × V))
    (valid : Valid edge pool pairs) (k : Nat) (enough : k ≤ pairs.length) :
    Valid edge pool (pairs.take k) ∧ (pairs.take k).length=k := by
  have split : endpoints pairs=endpoints (pairs.take k)++endpoints (pairs.drop k) := by
    have partition := congrArg (fun es : List (V × V) => endpoints es) (List.take_append_drop k pairs)
    simpa only [endpoints,List.flatMap_append] using partition.symm
  have distinct := valid.1
  rw [split] at distinct
  have subset : endpoints (pairs.take k) ⊆ endpoints pairs := by
    rw [split]
    exact fun _ hx => List.mem_append_left _ hx
  refine ⟨⟨(List.nodup_append.mp distinct).1,List.Subset.trans subset valid.2.1,
    fun p hp => valid.2.2 p (List.mem_of_mem_take hp)⟩,?_⟩
  simp only [List.length_take,Nat.min_eq_left enough]

theorem remainder_no_edges {V : Type u} (edge : V → V → Prop) (pool : List V)
    (pairs : List (V × V)) (valid : Valid edge pool pairs)
    (maximal : ∀ other,Valid edge pool other → other.length ≤ pairs.length) :
    ∀ a ∈ available pool (endpoints pairs),∀ b ∈ available pool (endpoints pairs),a ≠ b → ¬ edge a b := by
  intro a ha b hb different adjacent
  have aInfo := (mem_available a pool (endpoints pairs)).mp ha
  have bInfo := (mem_available b pool (endpoints pairs)).mp hb
  have newDistinct : (a::b::endpoints pairs).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨bInfo.2,valid.1⟩⟩
    intro member
    rcases List.mem_cons.mp member with equal | old
    · exact different equal
    · exact aInfo.2 old
  have newValid : Valid edge pool ((a,b)::pairs) := by
    refine ⟨newDistinct,?_,?_⟩
    · intro x hx
      change x ∈ a::b::endpoints pairs at hx
      rcases List.mem_cons.mp hx with atA | rest
      · exact atA ▸ aInfo.1
      · rcases List.mem_cons.mp rest with atB | old
        · exact atB ▸ bInfo.1
        · exact valid.2.1 old
    · intro p hp
      rcases List.mem_cons.mp hp with atNew | old
      · simpa only [atNew] using adjacent
      · exact valid.2.2 p old
  have impossible := maximal ((a,b)::pairs) newValid
  simp only [List.length_cons] at impossible
  omega

#check maximum
#print axioms maximum
#check truncate
#print axioms truncate
#check remainder_no_edges
#print axioms remainder_no_edges

end Erdos556External.MaximalMatching
