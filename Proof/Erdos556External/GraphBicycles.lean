module
import all Erdos556External.ActualCoreComponents

/-! Private candidate, Christian Hissibini. BFG §3.1 and Proposition3.6.
A supplied shortest odd base, a real internally disjoint standard path,
global length maximality, actual deletion and actual exterior components.
Existence of the base/initial bicycle and consecutive cycles is not asserted.
-/
namespace Erdos556External.GraphBicycles
open SimpleGraph Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

/-- A genuine shortest odd cycle. The cap7 is explicit until its recruitment
from the actual degree bound is proved. Paths list every cycle vertex once;
the closing edge is a field, not an omitted end condition. -/
structure OddBase {V:Type u} (G:SimpleGraph V) (t:Nat) where
  positive:1 ≤ t
  small:t ≤ 3
  path:Path G.Adj (2*t+1)
  close:G.Adj (path.vertex ⟨2*t,by omega⟩) (path.vertex ⟨0,by omega⟩)
  shortest:∀s:Nat,1 ≤ s → ∀R:Path G.Adj (2*s+1),
    G.Adj (R.vertex ⟨2*s,by omega⟩) (R.vertex ⟨0,by omega⟩) → t ≤ s

structure Bicycle {V:Type u} {G:SimpleGraph V} {t:Nat} (T:OddBase G t) (p:Nat) where
  long:3 ≤ p
  standard:Path G.Adj (p+1)
  first:standard.vertex ⟨0,by omega⟩=T.path.vertex ⟨0,by have h:=T.positive;omega⟩
  last:standard.vertex ⟨p,by omega⟩=T.path.vertex ⟨t,by have h:=T.positive;omega⟩
  clean:∀i j,standard.vertex i=T.path.vertex j → j.val=0 ∨ j.val=t

/-- The parameter is length, not the order of the union of vertices. -/
def HasLength {V:Type u} (G:SimpleGraph V) (k:Nat):Prop:=
  ∃t p:Nat,∃T:OddBase G t,Nonempty (Bicycle T p) ∧ p+t+1=k

def Maximal {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (_B:Bicycle T p):Prop:=∀d:Nat,1 ≤ d → d ≤ 2 → ¬HasLength G (p+t+1+d)

def OddBase.deleted {V:Type u} {G:SimpleGraph V} {t:Nat} (T:OddBase G t):Set V:=
  T.path.vertex '' {j:Fin (2*t+1)|j.val≠0 ∧ j.val≠t}

theorem OddBase.deleted_few {V:Type u} [Fintype V] {G:SimpleGraph V} {t:Nat}
    (T:OddBase G t):T.deleted.ncard ≤ 5 := by
  classical
  let a:Fin (2*t+1):=⟨0,by omega⟩
  let b:Fin (2*t+1):=⟨t,by omega⟩
  let A:Finset (Fin (2*t+1)):=(Finset.univ.erase a).erase b
  have different:b≠a := by
    intro same
    have values:=congrArg Fin.val same
    change t=0 at values
    have h:=T.positive
    omega
  have first:=Finset.card_erase_add_one (s:=Finset.univ) (a:=a) (Finset.mem_univ a)
  have hb:b∈Finset.univ.erase a:=by simp [different]
  have last:=Finset.card_erase_add_one (s:=Finset.univ.erase a) (a:=b) hb
  have equal:{j:Fin (2*t+1)|j.val≠0 ∧ j.val≠t}=(A:Set (Fin (2*t+1))) := by
    apply Set.ext
    intro j
    change (j.val≠0 ∧ j.val≠t) ↔ j∈A
    constructor
    · rintro ⟨zero,middle⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ j⟩⟩
      · intro same
        exact middle (congrArg Fin.val same)
      · intro same
        exact zero (congrArg Fin.val same)
    · intro member
      obtain ⟨notB,inFirst⟩:=Finset.mem_erase.mp member
      obtain ⟨notA,_⟩:=Finset.mem_erase.mp inFirst
      exact ⟨fun h=>notA (Fin.ext h),fun h=>notB (Fin.ext h)⟩
  have counted:T.deleted.ncard=A.card := by
    rw [OddBase.deleted,equal,Set.ncard_image_of_injective _ T.path.injective,Set.ncard_coe_finset]
  simp only [Finset.card_univ,Fintype.card_fin] at first
  change A.card+1=(Finset.univ.erase a).card at last
  have h:=T.small
  omega

def Bicycle.standardDeleted {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p):Path (G.induce T.deletedᶜ).Adj (p+1) where
  vertex i:=⟨B.standard.vertex i,by
    rintro ⟨j,hj,equal⟩
    rcases B.clean i j equal.symm with zero|middle
    · exact hj.1 zero
    · exact hj.2 middle⟩
  injective:=by
    intro i j equal
    exact B.standard.injective (congrArg Subtype.val equal)
  step:=by intro i;exact B.standard.step i

theorem Bicycle.nonextendible {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p) (maximal:Maximal B):¬PathExtension.Extends B.standardDeleted := by
  rintro ⟨d,one,two,R,first,last⟩
  let L:Path G.Adj (p+d+1):=
    { vertex:=fun i=>(R.vertex i).val
      injective:=by intro i j equal;exact R.injective (Subtype.ext equal)
      step:=by intro i;exact R.step i }
  have start:L.vertex ⟨0,by omega⟩=T.path.vertex ⟨0,by have h:=T.positive;omega⟩ := by
    have h:=congrArg Subtype.val first
    exact h.trans B.first
  have finish:L.vertex ⟨p+d,by omega⟩=T.path.vertex ⟨t,by have h:=T.positive;omega⟩ := by
    have h:=congrArg Subtype.val last
    exact h.trans B.last
  have clean:∀i j,L.vertex i=T.path.vertex j → j.val=0 ∨ j.val=t := by
    intro i j equal
    by_contra absent
    have other:j.val≠0 ∧ j.val≠t:=by simpa only [not_or] using absent
    exact (R.vertex i).property ⟨j,other,equal.symm⟩
  let longer:Bicycle T (p+d):={long:=by have h:=B.long;omega,standard:=L,first:=start,last:=finish,clean:=clean}
  exact maximal d one two ⟨t,p+d,T,⟨longer⟩,by omega⟩

/-- This is the full actual complement of the union T∪P. -/
def Bicycle.exterior {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p):Set V:=
  {v| (∀i,B.standard.vertex i≠v) ∧ (∀j,T.path.vertex j≠v)}

def Bicycle.exteriorGraph {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p):SimpleGraph B.exterior:=G.induce B.exterior

def Bicycle.exteriorMap {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p): B.exteriorGraph →g
      GraphPathComponents.outsideGraph (G.induce T.deletedᶜ) B.standardDeleted where
  toFun v:=
    ⟨⟨v.val,by
      rintro ⟨j,hj,equal⟩
      exact v.property.2 j equal⟩,by
      intro i equal
      exact v.property.1 i (congrArg Subtype.val equal)⟩
  map_rel':=by intro a b adjacent;exact adjacent

theorem Bicycle.exteriorMap_injective {V:Type u} {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p):Function.Injective B.exteriorMap := by
  intro a b equal
  apply Subtype.ext
  exact congrArg (fun x=>x.val.val) equal

theorem Bicycle.components {V:Type u} [Fintype V] {G:SimpleGraph V} {t p:Nat} {T:OddBase G t}
    (B:Bicycle T p)
    (bound:∀v:TwoPathExtension.Outside B.standardDeleted,
      Nat.card {w:TwoPathExtension.Outside B.standardDeleted //
        (GraphPathComponents.outsideGraph (G.induce T.deletedᶜ) B.standardDeleted).Reachable v w} ≤ 2):
    ∀v:B.exterior,Nat.card {w:B.exterior // B.exteriorGraph.Reachable v w} ≤ 2 := by
  classical
  intro v
  let f:{w:B.exterior // B.exteriorGraph.Reachable v w} →
      {w:TwoPathExtension.Outside B.standardDeleted //
        (GraphPathComponents.outsideGraph (G.induce T.deletedᶜ) B.standardDeleted).Reachable (B.exteriorMap v) w}:=
    fun w=>⟨B.exteriorMap w.val,w.property.map B.exteriorMap⟩
  have injective:Function.Injective f := by
    intro a b same
    apply Subtype.ext
    exact B.exteriorMap_injective (congrArg Subtype.val same)
  exact (Nat.card_le_card_of_injective f injective).trans (bound (B.exteriorMap v))

#check Bicycle.nonextendible
#print axioms Bicycle.nonextendible
#print axioms Bicycle.components
#print axioms OddBase.deleted_few
end Erdos556External.GraphBicycles
