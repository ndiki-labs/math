module
import all ShortExteriorSplice
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.ShortBicycleGrowth
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
set_option autoImplicit false
universe u

/-- An endpoint-preserving growth of the deleted-graph path can lengthen the
bicycle by any amount allowed by that growth. -/
theorem fixed_base {V : Type u} {G : SimpleGraph V} {t p upper : Nat}
    (T : OddBase G t) (B : Bicycle T p) (growth : ShortExteriorSplice.ExtendsBy B.standardDeleted upper) :
    ∃ d : Nat,1≤d ∧ d≤upper ∧ Nonempty (Bicycle T (p+d)) := by
  obtain ⟨d,one,bounded,R,first,last⟩ := growth
  let L : Path G.Adj (p+d+1) := {
    vertex := fun i=>(R.vertex i).val
    injective := by intro i j same;exact R.injective (Subtype.ext same)
    step := fun i=>R.step i
  }
  have start : L.vertex 0=T.path.vertex ⟨0,by have h:=T.positive;omega⟩ :=
    (congrArg Subtype.val first).trans B.first
  have finish : L.vertex (Fin.last (p+d))=T.path.vertex ⟨t,by have h:=T.positive;omega⟩ :=
    (congrArg Subtype.val last).trans B.last
  have clean : ∀ i j,L.vertex i=T.path.vertex j → j.val=0 ∨ j.val=t := by
    intro i j same
    by_contra other
    have outside : j.val≠0 ∧ j.val≠t := by simpa only [not_or] using other
    exact (R.vertex i).property ⟨j,outside,same.symm⟩
  exact ⟨d,one,bounded,⟨{
    long := by have h:=B.long;omega
    standard := L
    first := start
    last := finish
    clean := clean
  }⟩⟩

#print axioms fixed_base
end Erdos556External.ShortBicycleGrowth
