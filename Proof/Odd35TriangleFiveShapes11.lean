module
import all Odd35TriangleSmallBudget11

namespace Erdos556External.Odd35TriangleFiveShapes11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def Shape {V : Type u} {edge : V→V→Prop} (Q : Path edge 6) (b : V) (S : Finset (Fin 6)) : Prop :=
  ∀ i,edge b (Q.vertex i)↔i∈S

theorem masks {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (b : Exterior P Q apart) (rich : 3≤contacts Q b.val.val) :
    Shape Q b.val.val {0,2,4} ∨ Shape Q b.val.val {0,2,5} ∨
      Shape Q b.val.val {0,3,5} ∨ Shape Q b.val.val {1,3,5} := by
  classical
  let bits (i : Fin 6) := if G.Adj b.val.val (Q.vertex i) then 1 else 0
  have contactTotal : contacts Q b.val.val=bits 0+bits 1+bits 2+bits 3+bits 4+bits 5 := by
    unfold contacts
    rw [Fintype.card_subtype,Finset.card_filter]
    have all : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide
    simp [all,bits,Nat.add_assoc]
  rw [contactTotal] at rich
  have bitBound (i : Fin 6) : bits i≤1 := by
    unfold bits
    split <;> decide
  have notBoth (j k : Fin 6) (next : j.val+1=k.val) : bits j+bits k≤1 := by
    by_cases first : G.Adj b.val.val (Q.vertex j)
    · have last : ¬G.Adj b.val.val (Q.vertex k) := by
        intro edge
        apply ShortWindowDetours.no_lifted_extension P Q apart noDetour
        exact CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ link=>link.symm)
          (liftOutside P Q apart) b.val b.property j k next first edge
      simp [bits,first,last]
    simpa [bits,first] using bitBound k
  have a := notBoth 0 1 (by decide)
  have b' := notBoth 1 2 (by decide)
  have c := notBoth 2 3 (by decide)
  have d := notBoth 3 4 (by decide)
  have e := notBoth 4 5 (by decide)
  have bounds := (⟨bitBound 0,bitBound 1,bitBound 2,bitBound 3,bitBound 4,bitBound 5⟩ :
    bits 0≤1 ∧ bits 1≤1 ∧ bits 2≤1 ∧ bits 3≤1 ∧ bits 4≤1 ∧ bits 5≤1)
  rcases bounds with ⟨a0,a1,a2,a3,a4,a5⟩
  have options : (bits 0=1 ∧ bits 2=1 ∧ bits 4=1) ∨
    (bits 0=1 ∧ bits 2=1 ∧ bits 5=1) ∨ (bits 0=1 ∧ bits 3=1 ∧ bits 5=1) ∨
    (bits 1=1 ∧ bits 3=1 ∧ bits 5=1) := by omega
  have physical (i : Fin 6) : bits i=1 ↔ G.Adj b.val.val (Q.vertex i) := by simp [bits]
  have asShape (i j k : Fin 6) (di : i≠j) (dk : i≠k) (dj : j≠k)
      (x : bits i=1) (y : bits j=1) (z : bits k=1) : Shape Q b.val.val {i,j,k} := by
    let S : Finset (Fin 6) := {i,j,k}
    let fan := (Finset.univ : Finset (Fin 6)).filter (fun t=>G.Adj b.val.val (Q.vertex t))
    have included : S⊆fan := by
      intro n member
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _).mp x⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _).mp y⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _).mp z⟩
    have stock := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart noDetour) b.val b.property
    change 2*contacts Q b.val.val≤7 at stock
    have fanCount : fan.card=contacts Q b.val.val := (Fintype.card_subtype _).symm
    have size : S.card=3 := by
      have first : i∉({j,k} : Finset (Fin 6)) := by simp [di,dk]
      have last : j∉({k} : Finset (Fin 6)) := by simp [dj]
      rw [show S=insert i {j,k} by rfl,Finset.card_insert_of_notMem first,
        Finset.card_insert_of_notMem last,Finset.card_singleton]
    have eq : S=fan := Finset.eq_of_subset_of_card_le included (by omega)
    intro n
    change _↔n∈S
    rw [eq,Finset.mem_filter]
    simp
  rcases options with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact Or.inl (asShape 0 2 4 (by decide) (by decide) (by decide) x y z)
  · exact Or.inr (Or.inl (asShape 0 2 5 (by decide) (by decide) (by decide) x y z))
  · exact Or.inr (Or.inr (Or.inl (asShape 0 3 5 (by decide) (by decide) (by decide) x y z)))
  exact Or.inr (Or.inr (Or.inr (asShape 1 3 5 (by decide) (by decide) (by decide) x y z)))

theorem middle_edges {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (full : 6≤contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)) :
    (G.Adj (Q.vertex 1) (Q.vertex 4) ∧ G.Adj (Q.vertex 2) (Q.vertex 5)) ∨
    (G.Adj (Q.vertex 1) (Q.vertex 5) ∧ G.Adj (Q.vertex 2) (Q.vertex 4)) := by
  classical
  let S (i : Fin 6) := (Finset.univ : Finset (Fin 6)).filter (fun j=>G.Adj (Q.vertex i) (Q.vertex j))
  have separated : Disjoint (S 1) (S 2) := by
    apply Finset.disjoint_left.mpr
    intro j left right
    exact free _ _ _ ((Finset.mem_filter.mp left).2).symm ((Finset.mem_filter.mp right).2).symm (Q.step 1)
  have size (i : Fin 6) : (S i).card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  have yes : (S 1∪S 2)=(Finset.univ : Finset (Fin 6)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint separated,size,size,Finset.card_univ,Fintype.card_fin]
    exact full
  have oneOrTwo (i : Fin 6) : G.Adj (Q.vertex 1) (Q.vertex i) ∨ G.Adj (Q.vertex 2) (Q.vertex i) := by
    have mem : i∈S 1∪S 2 := by rw [yes]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp mem with h|h
    · exact Or.inl (Finset.mem_filter.mp h).2
    exact Or.inr (Finset.mem_filter.mp h).2
  rcases oneOrTwo 4 with l|l <;> rcases oneOrTwo 5 with r|r
  · exact False.elim (free _ _ _ l r (Q.step 4))
  · exact Or.inl ⟨l,r⟩
  · exact Or.inr ⟨r,l⟩
  exact False.elim (free _ _ _ l r (Q.step 4))

#print axioms masks
#print axioms middle_edges
end Erdos556External.Odd35TriangleFiveShapes11
