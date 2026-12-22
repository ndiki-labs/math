module
import all TeamC28Core
import all C28ZeroCutPaid

namespace Erdos556External.C28ZeroCutLift
open Erdos556 RamseyC9 SimpleGraph Even47Numerics
open TeamC28Profile (Payment)
open scoped Classical
set_option autoImplicit false

theorem bound {k : Nat} {paid : Payment} {colour : Erdos556.EdgeColouring (order k)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {profile : TeamC28Profile.Profile k paid} (K : TeamC28Core.Core colour sym c profile)
    (G : Graph (order k)) (A S B : List (Fin (order k))) (eqG : G=colourGraph colour sym c)
    (cover : (A++S++B).Perm K.vertices)
    (earlier : ∀ D : Set {v : Fin (order k) // v∈K.vertices},
      D.ncard<S.length → (K.graph.induce Dᶜ).Connected)
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat}
    (minimum : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 28) (stock : 22≤d)
    (aSize : A.length=12) (sSize : S.length=16) (bLo : 16≤B.length) (bHi : B.length<96)
    (cost : f (S++B).length+pairs (A++S).length-pairs S.length-1≤f s) :
    G.edgeCountIn (A++S++B)≤f s := by
  subst G
  let V := {v : Fin (order k) // v∈K.vertices}
  letI : Fintype V := List.Subtype.fintype K.vertices
  let embed : V ↪ Fin (order k) := ⟨Subtype.val,Subtype.val_injective⟩
  have relation (x y : V) :
      K.graph.Adj x y ↔ (colourGraph colour sym c).Adj (embed x) (embed y) := Iff.rfl
  let inA (x) (h : x∈A) : x∈K.vertices := cover.subset (List.mem_append_left B (List.mem_append_left S h))
  let inS (x) (h : x∈S) : x∈K.vertices := cover.subset (List.mem_append_left B (List.mem_append_right A h))
  let inB (x) (h : x∈B) : x∈K.vertices := cover.subset (List.mem_append_right (A++S) h)
  let left : List V := A.attachWith (·∈K.vertices) inA
  let middle : List V := S.attachWith (·∈K.vertices) inS
  let tail : List V := B.attachWith (·∈K.vertices) inB
  have mapLeft : left.map embed=A := List.attachWith_map_subtype_val inA
  have mapMiddle : middle.map embed=S := List.attachWith_map_subtype_val inS
  have mapTail : tail.map embed=B := List.attachWith_map_subtype_val inB
  have all (x : V) : x∈left++middle++tail := by
    have mem : x.val∈A++S++B := cover.symm.subset x.property
    rcases List.mem_append.mp mem with first|last
    · rcases List.mem_append.mp first with aHit|sHit
      · exact List.mem_append_left _ (List.mem_append_left _ ((List.mem_attachWith inA x).mpr aHit))
      exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_attachWith inS x).mpr sHit))
    exact List.mem_append_right _ ((List.mem_attachWith inB x).mpr last)
  have distinct : (left++middle++tail).Nodup := by
    apply List.Nodup.of_map (f := embed)
    simpa only [List.map_append,mapLeft,mapMiddle,mapTail] using once
  have separated (x : V) (hx : x∈left) (y : V) (hy : y∈tail) : ¬K.graph.Adj x y :=
    fun e=>noCross _ ((List.mem_attachWith inA x).mp hx) _ ((List.mem_attachWith inB y).mp hy)
      ((relation x y).mp e)
  have degreeEqual (x : V) : TwoPathExtension.degree K.graph.Adj x=
      (colourGraph colour sym c).degreeIn K.vertices x.val := by
    have reference := ActualCoreComponents.family_degree (colourGraph colour sym c)
      K.vertices K.distinct x
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact Eq.trans (sameCard _ _) reference
  have enough (x : V) : 22≤TwoPathExtension.degree K.graph.Adj x := by
    have perm : (colourGraph colour sym c).degreeIn (A++S++B) x.val=
        (colourGraph colour sym c).degreeIn K.vertices x.val := cover.countP_eq _
    rw [degreeEqual,←perm]
    exact stock.trans (minimum _ (cover.symm.subset x.property))
  have connectedEarlier (D : Set V) (small : D.ncard<16) : (K.graph.induce Dᶜ).Connected :=
    earlier D (by rwa [sSize])
  have paid := C28ZeroCutPaid.bound K.graph (colourGraph colour sym c) embed relation
    left middle tail distinct all separated enough connectedEarlier
    (by simpa only [left,List.length_attachWith] using aSize)
    (by simpa only [middle,List.length_attachWith] using sSize)
    (by simpa only [tail,List.length_attachWith] using bLo)
    (by simpa only [tail,List.length_attachWith] using bHi)
    (show (colourGraph colour sym c).edgeCountIn (middle.map embed++tail.map embed)≤f (S++B).length by
      simpa only [mapMiddle,mapTail] using right) avoid
  rw [mapLeft,mapMiddle,mapTail] at paid
  exact paid.trans (by simpa only [left,middle,List.length_attachWith,List.length_append] using cost)

#print axioms bound
end Erdos556External.C28ZeroCutLift
