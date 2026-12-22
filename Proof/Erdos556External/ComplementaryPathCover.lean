module
import all Erdos556.Statement
import all Splices

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-HALL-RESERVES-OPPOSEES-DEUX-COTES.md, "Deux chemins
complémentaires couvrent un côté". Empty and singleton paths are allowed.
No edges between the two cleaned sides are required or used.
-/
namespace Erdos556External.ComplementaryPathCover

open Erdos556 Erdos556Splices

theorem chain_tail {V : Type u} {edge : V → V → Prop} {vertices : List V}
    (chain : Chain edge vertices) : Chain edge vertices.tail := by
  cases chain with
  | nil => exact .nil
  | single x => exact .nil
  | cons _ tail => exact tail

theorem chain_partition {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=red ∨ colour x y=green) :
    ∃ R G : List (Fin N),(R++G).Perm vertices ∧
      Chain (fun x y => colour x y=red) R ∧ Chain (fun x y => colour x y=green) G := by
  induction vertices with
  | nil => exact ⟨[],[],.refl _,.nil,.nil⟩
  | cons v vertices ih =>
    have tailDistinct := (List.nodup_cons.mp distinct).2
    have fresh := (List.nodup_cons.mp distinct).1
    obtain ⟨R,G,perm,redChain,greenChain⟩ := ih tailDistinct
      (fun x hx y hy diff => palette x (List.mem_cons_of_mem v hx) y (List.mem_cons_of_mem v hy) diff)
    cases R with
    | nil => exact ⟨[v],G,by simpa using List.Perm.cons v perm,.single v,greenChain⟩
    | cons r rs =>
      cases G with
      | nil =>
        refine ⟨r::rs,[v],?_,redChain,.single v⟩
        exact (List.perm_middle (l₁ := r::rs) (l₂ := []) (a := v)).trans (by simpa using List.Perm.cons v perm)
      | cons g gs =>
        have rIn : r ∈ vertices := perm.mem_iff.mp (by simp)
        have gIn : g ∈ vertices := perm.mem_iff.mp (by simp)
        have vrDifferent : v ≠ r := fun eq => fresh (eq ▸ rIn)
        have vgDifferent : v ≠ g := fun eq => fresh (eq ▸ gIn)
        have coveredDistinct := perm.symm.nodup tailDistinct
        have rgDifferent : r ≠ g :=
          (List.nodup_append.mp coveredDistinct).2.2 r (by simp) g (by simp)
        by_cases vr : colour v r=red
        · exact ⟨v::r::rs,g::gs,List.Perm.cons v perm,.cons vr redChain,greenChain⟩
        · by_cases vg : colour v g=green
          · refine ⟨r::rs,v::g::gs,?_,redChain,.cons vg greenChain⟩
            exact List.perm_middle.trans (List.Perm.cons v perm)
          · have vrGreen : colour v r=green :=
              (palette v (by simp) r (List.mem_cons_of_mem v rIn) vrDifferent).resolve_left vr
            have vgRed : colour v g=red :=
              (palette v (by simp) g (List.mem_cons_of_mem v gIn) vgDifferent).resolve_right vg
            rcases palette r (List.mem_cons_of_mem v rIn) g (List.mem_cons_of_mem v gIn) rgDifferent with rg | rg
            · refine ⟨v::g::r::rs,gs,?_,.cons vgRed (.cons ((symmetric g r).trans rg) redChain),chain_tail greenChain⟩
              have moved : ((v::g::r::rs)++gs).Perm (v::((r::rs)++g::gs)) :=
                List.Perm.cons v List.perm_middle.symm
              exact moved.trans (List.Perm.cons v perm)
            · refine ⟨rs,v::r::g::gs,?_,chain_tail redChain,.cons vrGreen (.cons rg greenChain)⟩
              have moved : (rs++v::r::g::gs).Perm (v::((r::rs)++g::gs)) :=
                List.perm_middle.trans (List.Perm.cons v List.perm_middle)
              exact moved.trans (List.Perm.cons v perm)

theorem simple_partition {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=red ∨ colour x y=green) :
    ∃ R G : List (Fin N),(R++G).Perm vertices ∧
      Simple (fun x y => colour x y=red) R ∧ Simple (fun x y => colour x y=green) G ∧
      Disjoint R G ∧ vertices.length ≤ (R.length-1)+(G.length-1)+2 := by
  obtain ⟨R,G,perm,redChain,greenChain⟩ := chain_partition vertices distinct colour symmetric red green palette
  have split := List.nodup_append.mp (perm.symm.nodup distinct)
  refine ⟨R,G,perm,⟨split.1,redChain⟩,⟨split.2.1,greenChain⟩,split.2.2,?_⟩
  have size := perm.length_eq
  simp only [List.length_append] at size
  omega

#check chain_tail
#print axioms chain_tail
#check chain_partition
#print axioms chain_partition
#check simple_partition
#print axioms simple_partition

end Erdos556External.ComplementaryPathCover
