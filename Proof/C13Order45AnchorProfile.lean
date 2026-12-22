module
import all C13Order45ChordRoutes
import all C13Order45ReturnCounts

/-! Christian Hissibini, private. Record the actual positions with a
clique contact and charge their effect on the marked attachment rows. -/
namespace Erdos556External.C13Order45AnchorProfile

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev Position {n : Nat} {G : Graph n} (T : Triangular G) := Fin (T.route.length+1)
abbrev vertex {n : Nat} {G : Graph n} (T : Triangular G) := T.route.route.path.vertex

structure Chord {n : Nat} {G : Graph n} (T : Triangular G) where
  a : Position T
  b : Position T
  edge : (relation G).Adj (vertex T a) (vertex T b)

def disjointIntervals (i a b j : Nat) : Prop :=
  max i a<min b j ∨ max b j<min i a

instance (i a b j : Nat) : Decidable (disjointIntervals i a b j) := by
  unfold disjointIntervals
  infer_instance

private def bends (i a b j : Nat) : List Nat :=
  if disjointIntervals i a b j then
    [C13Order45ChordRoutes.distance i a+1+C13Order45ChordRoutes.distance b j]
  else []

def lengths {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T)) (i j : Position T) : List Nat :=
  C13Order45ChordRoutes.distance i.val j.val :: (
    match C with
    | none => []
    | some c => bends i.val c.a.val c.b.val j.val++bends i.val c.b.val c.a.val j.val)

theorem realize {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T))
    {i j : Position T} {d : Nat} (seen : d∈lengths C i j) :
    Nonempty (On (relation G) d (vertex T i) (vertex T j) (Set.range (vertex T))) := by
  rcases List.mem_cons.mp seen with rfl|extra
  · exact C13Order45ChordRoutes.line T i j
  cases C with
  | none => exact (List.not_mem_nil extra).elim
  | some C =>
    have valid {a b : Position T} (arc : (relation G).Adj (vertex T a) (vertex T b))
        (mem : d∈bends i.val a.val b.val j.val) :
        Nonempty (On (relation G) d (vertex T i) (vertex T j) (Set.range (vertex T))) := by
      unfold bends at mem
      split at mem
      · rename_i apart
        obtain rfl := List.mem_singleton.mp mem
        exact C13Order45ChordRoutes.bent T i a b j arc apart
      exact (List.not_mem_nil mem).elim
    rcases List.mem_append.mp extra with one|other
    · exact valid C.edge one
    exact valid ((relation G).symmetric C.edge) other

noncomputable def active {n : Nat} {G : Graph n} (T : Triangular G) : Finset (Position T) :=
  Finset.univ.filter (fun i=>0<(attachments G T.vertices (vertex T i)).card)

def blocks {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T))
    (i j : Position T) (q : Nat) : Bool :=
  (lengths C i j).any (fun d=>decide (threshold T.a≤q+1+d ∧ q+1+d<T.route.length))

def sameAnchor {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T))
    (i j : Position T) : Bool :=
  (lengths C i j).any (fun d=>decide (threshold T.a≤d ∧ d<T.route.length))

theorem single {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T))
    {i j : Position T} (atJ : j∈active T) (blocked : sameAnchor C i j=true) :
    (attachments G T.vertices (vertex T i)).card≤1 := by
  classical
  obtain ⟨d,seen,allows⟩ := List.any_eq_true.mp blocked
  have ⟨lo,hi⟩ := (of_decide_eq_true allows : threshold T.a≤d ∧ d<T.route.length)
  obtain ⟨P⟩ := realize C seen
  have positive : 0<(attachments G T.vertices (vertex T j)).card := (Finset.mem_filter.mp atJ).2
  obtain ⟨w,hw⟩ := Finset.card_pos.mp positive
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have aw := C13Order45CommonAnchors.coincident T P (attached ha) (attached hw) lo hi
  have bw := C13Order45CommonAnchors.coincident T P (attached hb) (attached hw) lo hi
  exact aw.trans bw.symm

noncomputable def fee {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T))
    (A : Finset (Position T)) (i : Position T) : Nat :=
  if A.Nonempty ∧ ∃ j∈A,sameAnchor C i j=true then 1 else clique T.a-1

theorem cliqueContacts {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T)) :
    directed G (pathSet T) (cliqueSet T.vertices)≤∑ i∈active T,fee C (active T) i := by
  classical
  let V : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
  rw [directed_rows,show pathSet T=Finset.univ.map V from rfl,Finset.sum_map]
  have tally (i : Position T) : (row G (cliqueSet T.vertices) (V i)).card=
      (attachments G T.vertices (vertex T i)).card :=
    (earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T _
  simp only [tally]
  have erase : ∑ i : Position T,(attachments G T.vertices (vertex T i)).card =
      ∑ i∈active T,(attachments G T.vertices (vertex T i)).card := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i _ notActive
    by_contra! many
    exact notActive (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero many⟩)
  rw [erase]
  apply Finset.sum_le_sum
  intro i hi
  unfold fee
  split
  · rename_i h
    obtain ⟨j,atJ,blocked⟩ := h.2
    exact single T C atJ blocked
  exact (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
    G T.vertices T.complete T.maximal (T.route.route.exterior i)

def Allowed {n : Nat} {G : Graph n} {T : Triangular G} (C : Option (Chord T))
    (A : Finset (Position T)) (q : Nat) (i : Position T) : Prop :=
  ∀ j∈A,blocks C i j 0=false ∧ blocks C i j q=false

theorem markedAllowed {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T))
    {x z : Fin n} {q : Nat} (xMark : x∈marked T) (zMark : z∈marked T)
    (P : On (relation G) q x z (↑(exterior T) : Set (Fin n)))
    (i : Position T) (edge : (relation G).Adj z (vertex T i)) : Allowed C (active T) q i := by
  intro j atJ
  have positive : 0<(attachments G T.vertices (vertex T j)).card := (Finset.mem_filter.mp atJ).2
  obtain ⟨a,aJ⟩ := Finset.card_pos.mp positive
  have denial {t : Nat} {u : Fin n} (uMark : u∈marked T)
      (R : On (relation G) t u z (↑(exterior T) : Set (Fin n))) : blocks C i j t=false := by
    apply Bool.eq_false_of_ne_true
    intro checked
    obtain ⟨ell,seen,allows⟩ := List.any_eq_true.mp checked
    have ⟨lo,hi⟩ := (of_decide_eq_true allows : threshold T.a≤t+1+ell ∧ t+1+ell<T.route.length)
    obtain ⟨Q⟩ := realize C seen
    exact C13Order45CommonAnchors.noMarkedAttachment T uMark R Q (attached aJ) lo hi edge
  let Z : On (relation G) 0 z z (↑(exterior T) : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>(Finset.mem_filter.mp zMark).1⟩
  exact ⟨denial zMark Z,denial xMark P⟩

#print axioms cliqueContacts
#print axioms markedAllowed
end Erdos556External.C13Order45AnchorProfile
