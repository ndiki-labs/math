module
import all Erdos556External.RootedEndRegion
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Christian Hissibini. Join actual simple walks whose only common
vertex is their prescribed join. In a terminal region, a simple
route from its gate to the outside never enters its interior. -/
namespace Erdos556External.RootedWalkJoin

open SimpleGraph RootedEndRegion
set_option autoImplicit false
universe u

theorem append_simple {V : Type u} {G : SimpleGraph V} {x y z : V}
    (P : G.Walk x y) (Q : G.Walk y z)
    (simpleP : P.IsPath) (simpleQ : Q.IsPath)
    (overlap : ∀ v,v∈P.support → v∈Q.support → v=y) : (P.append Q).IsPath := by
  have Qform : Q.support=y::Q.support.tail := by
    have form := List.cons_head_tail Q.support_ne_nil
    rw [Q.head_support] at form
    exact form.symm
  have factor := simpleQ.support_nodup
  rw [Qform] at factor
  have tail := List.nodup_cons.1 factor
  rw [Walk.isPath_def,Walk.support_append]
  apply List.nodup_append.2
  refine ⟨simpleP.support_nodup,tail.2,?_⟩
  intro v hp w hq equality
  subst w
  have also : v∈Q.support := by rw [Qform];exact List.mem_cons_of_mem _ hq
  exact tail.1 (overlap v hp also ▸ hq)

theorem tail_avoids {V : Type u} {G : SimpleGraph V} {far : V}
    (R : Region G far) (tail : G.Walk R.gate far) (simple : tail.IsPath) :
    ∀ v,v∈tail.support → v∉R.interior := by
  classical
  intro v member enters
  obtain ⟨i,hit,bound⟩ := Walk.mem_support_iff_exists_getVert.1 member
  let inside (n : Nat) : Prop := tail.getVert n∈R.interior
  let j := Nat.findGreatest inside tail.length
  have atI : inside i := by
    change tail.getVert i∈R.interior
    rw [hit]
    exact enters
  have placed : inside j := Nat.findGreatest_spec bound atI
  have fit : j≤tail.length := Nat.findGreatest_le tail.length
  have earlier : j<tail.length := by
    by_contra! equal
    have endHere : j=tail.length := by omega
    exact R.farOut (by simpa only [inside,endHere,tail.getVert_length] using placed)
  have nextOutside : ¬inside (j+1) :=
    Nat.findGreatest_is_greatest (P := inside) (show j<j+1 by omega) (by omega)
  have edge := tail.adj_getVert_succ earlier
  have finished : tail.getVert (j+1)=R.gate :=
    (R.boundary (tail.getVert j) placed _ edge).resolve_left nextOutside
  have sameIndex := simple.getVert_injOn (show j+1≤tail.length by omega)
    (show 0≤tail.length by omega) (finished.trans tail.getVert_zero.symm)
  omega

#check append_simple
#print axioms append_simple
#check tail_avoids
#print axioms tail_avoids

end Erdos556External.RootedWalkJoin
