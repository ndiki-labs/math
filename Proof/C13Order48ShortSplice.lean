module
public meta import Lean.PrivateName
import all C13TerminalPentagonSplice
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. The order-48 terminal splices use
six, eight or ten edges on one shore and five to nine across shores. -/
namespace Erdos556External.C13Order48ShortSplice

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PathsOnDisjointSets (On connect closes)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "shortSplice48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalPentagonSplice name.getId))

private abbrev Arc (a b : Fin 5) (d : Nat) : Prop :=
  cycleStep a d=b ∨ cycleStep b d=a

private theorem short_arcs : ∀ a b u v : Fin 5,
    ∃ i j : Fin 5, Arc a u i.val ∧ Arc v b j.val ∧ (i.val+j.val)%2=0 ∧ i.val+j.val≤4 := by
  decide +kernel

abbrev SameSix {m : Nat} (H : RamseyC9.Graph m) (x y : Fin m) : Prop :=
  ∀ l,6≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y)

abbrev Across {m : Nat} (H : RamseyC9.Graph m) (x y : Fin m) : Prop :=
  ∀ l,5≤l→l≤9→l%2=1→Nonempty (H.SimplePath l x y)

theorem bridge {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} {a b u v : Fin 5}
    (ax : (relation G).Adj (P.vertices a) (F x)) (by' : (relation G).Adj (Q.vertices b) (F y))
    (cut : (relation G).Adj (P.vertices u) (Q.vertices v))
    (routes : SameSix (relation (G.induced F F.injective)) x y ∨
      ((a≠u ∨ b≠v) ∧ Across (relation (G.induced F F.injective)) x y)) :
    G.ContainsCycle 13 := by
  rcases routes with same|across
  · obtain ⟨i,j,one,two,parity,short⟩ := short_arcs a b u v
    obtain ⟨route⟩ := same (10-i.val-j.val) (by omega) (by omega) (by omega)
    exact (shortSplice48% Erdos556External.C13TerminalPentagonSplice.join) G P Q F apart pc qc
      ax by' cut route one two i.isLt j.isLt (by omega)
  exact C13TerminalPentagonSplice.closes_with_one_cut G P Q F apart pc qc ax by' cut (Or.inr across)

private theorem vertex_arcs : ∀ a b u v : Fin 5,a≠u→b≠v→∀ par : Bool,
    ∃ i j : Fin 5,Arc a u i.val ∧ Arc v b j.val ∧
      (if par then (i.val+j.val)%2=0 ∧ 2≤i.val+j.val ∧ i.val+j.val≤4
       else (i.val+j.val)%2=1 ∧ 3≤i.val+j.val ∧ i.val+j.val≤7) := by decide +kernel

theorem via_reserved {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    {w : Fin n} (wP : w∉Set.range P.vertices) (wQ : w∉Set.range Q.vertices)
    {x y : Fin m} {a b u v : Fin 5} (newP : a≠u) (newQ : b≠v)
    (ax : (relation G).Adj (P.vertices a) (F x)) (by' : (relation G).Adj (Q.vertices b) (F y))
    (enter : (relation G).Adj (P.vertices u) w) (leave : (relation G).Adj w (Q.vertices v))
    (routes :
      (∀ l,2≤l→l≤6→l%2=0→Nonempty (On (relation (G.induced F F.injective)) l y x {z | F z≠w})) ∨
      (∀ l,5≤l→l≤7→l%2=1→Nonempty (On (relation (G.induced F F.injective)) l y x {z | F z≠w}))) :
    G.ContainsCycle 13 := by
  have construct {i j l : Nat} (iFit : i<5) (jFit : j<5)
      (first : Arc a u i) (second : Arc v b j)
      (R : On (relation (G.induced F F.injective)) l y x {z | F z≠w})
      (length : i+j+l+4=13) : G.ContainsCycle 13 := by
    obtain ⟨A⟩ := C13PathsOnDisjointSets.rim G P iFit first
    obtain ⟨B⟩ := C13PathsOnDisjointSets.rim G Q jFit second
    let pin : On (relation G) 0 w w {w} :=
      ⟨⟨fun _=>w,fun i j _=>Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;change i.val=j.val;omega),rfl,rfl,fun i=>Fin.elim0 i⟩,fun _=>rfl⟩
    let middle := connect A pin (Set.disjoint_left.mpr (by
      intro z hz same
      change z=w at same
      exact wP (same ▸ hz))) enter
    let both := connect middle B (Set.disjoint_left.mpr (by
      intro z onLeft onRight
      rcases onLeft with onP|atW
      · exact Set.disjoint_left.mp apart onP onRight
      change z=w at atW
      exact wQ (atW ▸ onRight))) leave
    let support : Set (Fin n) := {z | z∈Set.range F ∧ z≠w}
    let terminal : On (relation G) l (F y) (F x) support :=
      ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective R.path,
        fun j=>⟨⟨R.path.vertex j,rfl⟩,R.contained j⟩⟩
    have sub : support⊆Set.range F := fun _ h=>h.1
    have clean : Disjoint ((Set.range P.vertices∪{w})∪Set.range Q.vertices) support := by
      rw [Set.disjoint_union_left,Set.disjoint_union_left]
      exact ⟨⟨pc.mono_right sub,Set.disjoint_left.mpr (by
        intro z eq hz
        change z=w at eq
        exact hz.2 eq)⟩,qc.mono_right sub⟩
    let whole := connect both terminal clean by'
    have closed := closes G whole ((relation G).symmetric ax)
    rwa [show (((i+1+0)+1+j)+1+l)+1=13 by omega] at closed
  rcases routes with same|across
  · obtain ⟨i,j,one,two,parity,lo,hi⟩ := vertex_arcs a b u v newP newQ false
    obtain ⟨R⟩ := same (9-i.val-j.val) (by omega) (by omega) (by omega)
    exact construct i.isLt j.isLt one two R (by omega)
  obtain ⟨i,j,one,two,parity,lo,hi⟩ := vertex_arcs a b u v newP newQ true
  obtain ⟨R⟩ := across (9-i.val-j.val) (by omega) (by omega) (by omega)
  exact construct i.isLt j.isLt one two R (by omega)

#print axioms bridge
#print axioms via_reserved
end Erdos556External.C13Order48ShortSplice

