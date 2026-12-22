module
public meta import Lean.PrivateName
import all Erdos556External.CommonNeighborExtension
import all Erdos556External.GraphPathComponents
import Lean

/-! Private selected producer, Christian Hissibini. r85 threshold188
end-block argument specialized to threshold116 (low25/high26).
The high-degree exterior is the ACTUAL full complement of P. The block
and its rooted paths are not constructed by this intermediate producer.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.EvenHighExterior26
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false
macro "exteriorComponentFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.GraphPathComponents name.getId))

def High {V : Type u} [Fintype V] {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) : Set (Outside P) :=
  {x | 26≤outsideContacts P x.val}

theorem low_neighbors_unique {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+106≤4*δ) (absent : ¬Extends P)
    (z x y : Outside P) (xz : G.Adj x.val z.val) (zy : G.Adj z.val y.val)
    (lowX : outsideContacts P x.val≤25) (lowY : outsideContacts P y.val≤25) : x=y := by
  by_contra different
  have distinct : x.val≠y.val := fun same=>different (Subtype.ext same)
  have mx:=minimum x.val
  have my:=minimum y.val
  have sx:=degree_split P x.val
  have sy:=degree_split P y.val
  exact absent (CommonNeighborExtension.extend_through_common (fun _ _ e=>e.symm)
    (fun _ e=>G.irrefl e) P x.val y.val z.val distinct x.property y.property z.property
    xz zy (by omega))

/-- Each actual high vertex loses at most one neighbor on restriction to
the high subtype. The lost-neighbor injection is proved explicitly. -/
theorem high_minimum {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+106≤4*δ) (absent : ¬Extends P) :
    ∀ x : High P,25≤degree ((GraphPathComponents.outsideGraph G P).induce (High P)).Adj x := by
  classical
  intro x
  let A:={y : Outside P // G.Adj x.val.val y.val}
  let B:={y : High P // G.Adj x.val.val y.val.val}
  let code : A → Option B:=fun y=>if h:y.val∈High P then some ⟨⟨y.val,h⟩,y.property⟩ else none
  have injective : Function.Injective code := by
    intro y z same
    by_cases hy:y.val∈High P
    · by_cases hz:z.val∈High P
      · have physical : y.val=z.val := congrArg (fun t : B=>t.val.val)
          (Option.some.inj (by simpa only [code,dif_pos hy,dif_pos hz] using same))
        exact Subtype.ext physical
      · simp only [code,dif_pos hy,dif_neg hz,reduceCtorEq] at same
    · by_cases hz:z.val∈High P
      · simp only [code,dif_neg hy,dif_pos hz,reduceCtorEq] at same
      · have lowY : outsideContacts P y.val.val≤25 := by change ¬26≤outsideContacts P y.val.val at hy;omega
        have lowZ : outsideContacts P z.val.val≤25 := by change ¬26≤outsideContacts P z.val.val at hz;omega
        exact Subtype.ext (low_neighbors_unique G minimum P margin absent x.val y.val z.val
          y.property.symm z.property lowY lowZ)
  have loss:=Fintype.card_le_of_injective code injective
  simp only [Fintype.card_option] at loss
  have many : 26≤Fintype.card A := x.property
  change 25≤Fintype.card B
  omega

/-- Either recruit the actual nonempty high graph with minimum25, or
classify EVERY actual exterior component, including sizes one and two. -/
theorem high_core_or_small_components {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+106≤4*δ) (absent : ¬Extends P) :
    (Nonempty (High P) ∧ ∀ x : High P,
      25≤degree ((GraphPathComponents.outsideGraph G P).induce (High P)).Adj x) ∨
    (∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  by_cases present : Nonempty (High P)
  · exact Or.inl ⟨present,high_minimum G minimum P margin absent⟩
  · right
    apply (exteriorComponentFact% Erdos556External.GraphPathComponents.matching_components)
      (GraphPathComponents.outsideGraph G P)
    intro z x y zx zy
    have low (x : Outside P) : outsideContacts P x.val≤25 := by
      by_contra big
      exact present ⟨⟨x,by change 26≤outsideContacts P x.val;omega⟩⟩
    exact low_neighbors_unique G minimum P margin absent z x y zx.symm zy (low x) (low y)

#check high_core_or_small_components
#print axioms high_core_or_small_components
end Erdos556External.EvenHighExterior26
