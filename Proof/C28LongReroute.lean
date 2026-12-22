module
import all C28LongFans

namespace Erdos556External.C28LongReroute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

abbrev Slot (q a : Nat) := Fin (q+1) ⊕ Fin a

structure Order (q a d : Nat) where
  position : Fin (q+d+1) → Slot q a
  distinct : Function.Injective position
  first : position 0=.inl 0
  last : position (Fin.last (q+d))=.inl (Fin.last q)

def project {V : Type u} {q a : Nat} (old : Fin (q+1) → V) (fresh : Fin a → V) :
    Slot q a → V := Sum.elim old fresh

private theorem one_to_one {V : Type u} {q a : Nat} (old : Fin (q+1) → V) (fresh : Fin a → V)
    (oldOne : Function.Injective old) (newOne : Function.Injective fresh)
    (separate : ∀ i j,old i≠fresh j) : Function.Injective (project old fresh) := by
  intro x y eq
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (oldOne eq)
    | inr y => exact False.elim (separate x y eq)
  | inr x =>
    cases y with
    | inl y => exact False.elim (separate y x eq.symm)
    | inr y => exact congrArg Sum.inr (newOne eq)

theorem extension_of_order {V : Type u} {p q a d : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (fresh : Fin a→V)
    (once : Function.Injective fresh) (inside : ∀ i j,P.vertex i≠fresh j)
    (outside : ∀ i j,Q.vertex i≠fresh j) (lower : 1≤d) (upper : d≤2)
    (O : Order q a d) (edges : ∀ i : Fin (q+d),
      G.Adj (project Q.vertex fresh (O.position i.castSucc))
        (project Q.vertex fresh (O.position i.succ))) : OutsideExtension P Q := by
  let R : Path G.Adj (q+d+1) :=
    ⟨project Q.vertex fresh ∘ O.position,
      (one_to_one Q.vertex fresh Q.injective once outside).comp O.distinct,edges⟩
  refine ⟨d,lower,upper,R,?_,?_,?_⟩
  · change project Q.vertex fresh (O.position 0)=Q.vertex 0
    rw [O.first]
    rfl
  · change project Q.vertex fresh (O.position (Fin.last (q+d)))=Q.vertex (Fin.last q)
    rw [O.last]
    rfl
  intro i j
  change P.vertex i≠project Q.vertex fresh (O.position j)
  rcases O.position j with v|z
  · exact apart i v
  exact inside i z

/-- Either both attachment sets are disjointly realized, giving an extension,
or they have combined cardinality at most two whenever both are nonempty. -/
theorem payment_of_clash {Z : Type u} [Fintype Z] (A B : Finset Z)
    (clash : ∀ x∈A,∀ y∈B,x=y) (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) :
    A.card+B.card≤2 := by
  obtain ⟨x,hx⟩ := nonemptyA
  obtain ⟨y,hy⟩ := nonemptyB
  have subA : A⊆{y} := fun _ h=>Finset.mem_singleton.mpr (clash _ h y hy)
  have subB : B⊆{x} := fun _ h=>Finset.mem_singleton.mpr (clash x hx _ h).symm
  have a := Finset.card_le_card subA
  have b := Finset.card_le_card subB
  simp only [Finset.card_singleton] at a b
  omega

theorem fan_of_common {V : Type u} [Fintype V] {p q a : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (h : Nat) (room : h+3≤q) (i j : Fin 4) (gap : i.val+1<j.val)
    (D : Finset (Exterior P Q apart)) (card : a≤D.card)
    (edges : ∀ z∈D,
      G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val ∧
        G.Adj (firstRows (liftOutside P Q apart) h room j).val z.val.val) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun r (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a) := by
  obtain ⟨pick⟩ : Nonempty (Fin a ↪ ↥D) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using card)
  exact ⟨⟨i,j,gap,fun k=>(pick k).val,fun _ _ eq=>pick.injective (Subtype.ext eq),
    fun k=>(edges _ (pick k).property).1,fun k=>(edges _ (pick k).property).2⟩⟩

#print axioms extension_of_order
#print axioms fan_of_common
end Erdos556External.C28LongReroute
