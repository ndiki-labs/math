module
import all RamseyC12.Graph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Christian Hissibini, private. Choose the shortest exterior
connection with distinct prescribed clique labels and at least one
label outside the reserved pair. Its internal vertices and their
neighborhoods have the separation properties used in the large-clique count. -/
namespace Erdos556External.C12ExteriorGeodesic

open SimpleGraph
set_option autoImplicit false
universe u v

def LabelPair {V : Type u} {K : Type v} (attach : V→K→Prop)
    (available : K→Prop) (x y : V) : Prop :=
  x≠y ∧ ∃ a b,available a ∧ attach x a ∧ attach y b ∧ a≠b

structure MinimumConnection {V : Type u} {K : Type v}
    (G : SimpleGraph V) (attach : V→K→Prop) (available : K→Prop) where
  x : V
  y : V
  pair : LabelPair attach available x y
  walk : G.Walk x y
  path : walk.IsPath
  minimal : ∀ x' y',LabelPair attach available x' y' → ∀ q : G.Walk x' y',walk.length≤q.length

theorem choose_connection {V : Type u} {K : Type v} (G : SimpleGraph V)
    (attach : V→K→Prop) (available : K→Prop)
    (existsPair : ∃ x y,LabelPair attach available x y ∧ G.Reachable x y) :
    Nonempty (MinimumConnection G attach available) := by
  classical
  let has (k : Nat) := ∃ x y,LabelPair attach available x y ∧ G.Reachable x y ∧ G.dist x y=k
  obtain ⟨x,y,eligible,reach⟩ := existsPair
  have possible : ∃ k,has k := ⟨_,x,y,eligible,reach,rfl⟩
  obtain ⟨a,b,pair,reach,shortest⟩ := Nat.find_spec possible
  obtain ⟨p,path,distance⟩ := reach.exists_path_of_dist
  refine ⟨⟨a,b,pair,p,path,?_⟩⟩
  intro a' b' pair' q
  have lower : Nat.find possible≤G.dist a' b' := Nat.find_min' possible ⟨a',b',pair',q.reachable,rfl⟩
  exact ((distance.trans shortest).le.trans lower).trans (G.dist_le q)

theorem interior_unattached {V : Type u} {K : Type v} {G : SimpleGraph V}
    {attach : V→K→Prop} {available : K→Prop}
    (C : MinimumConnection G attach available) (i : Nat) (positive : 0 < i)
    (before : i < C.walk.length) (c : K) :
    ¬attach (C.walk.getVert i) c := by
  intro touches
  obtain ⟨_,a,b,availableA,fromX,fromY,distinct⟩ := C.pair
  have differentX : C.x≠C.walk.getVert i := by
    intro equal
    have same : C.walk.getVert 0=C.walk.getVert i := C.walk.getVert_zero.trans equal
    have indices := C.path.getVert_injOn (show 0≤C.walk.length by omega)
      (show i≤C.walk.length by omega) same
    omega
  have differentY : C.walk.getVert i≠C.y := by
    intro equal
    have same := equal.trans C.walk.getVert_length.symm
    have indices := C.path.getVert_injOn (show i≤C.walk.length by omega)
      (Nat.le_refl C.walk.length) same
    omega
  by_cases same : c=a
  · have eligible : LabelPair attach available (C.walk.getVert i) C.y :=
      ⟨differentY,a,b,availableA,same ▸ touches,fromY,distinct⟩
    have length := C.minimal _ _ eligible (C.walk.drop i)
    rw [Walk.drop_length] at length
    omega
  have eligible : LabelPair attach available C.x (C.walk.getVert i) :=
    ⟨differentX,a,c,availableA,fromX,touches,fun equal=>same equal.symm⟩
  have length := C.minimal _ _ eligible (C.walk.take i)
  rw [Walk.take_length,min_eq_left (by omega)] at length
  omega

theorem no_neighbor_attachment {V : Type u} {K : Type v} {G : SimpleGraph V}
    {attach : V→K→Prop} {available : K→Prop}
    (C : MinimumConnection G attach available) (i : Nat) (twoBefore : 2 ≤ i)
    (before : i + 2 ≤ C.walk.length) (z : V) (inRow : G.Adj (C.walk.getVert i) z) (c : K) :
    ¬attach z c := by
  intro touches
  obtain ⟨different,a,b,availableA,fromX,fromY,distinct⟩ := C.pair
  have zNotX : z≠C.x := by
    intro atX
    have chord : G.Adj C.x (C.walk.getVert i) := atX ▸ inRow.symm
    let q := Walk.cons chord (C.walk.drop i)
    have pressure := C.minimal C.x C.y C.pair q
    simp only [q,Walk.length_cons,Walk.drop_length] at pressure
    omega
  have zNotY : z≠C.y := by
    intro atY
    have chord : G.Adj (C.walk.getVert i) C.y := atY ▸ inRow
    let q := (C.walk.take i).append (Walk.cons chord Walk.nil)
    have pressure := C.minimal C.x C.y C.pair q
    simp only [q,Walk.length_cons,Walk.length_nil,Walk.length_append,Walk.take_length,
      min_eq_left (show i≤C.walk.length by omega)] at pressure
    omega
  by_cases same : c=a
  · have eligible : LabelPair attach available z C.y :=
      ⟨zNotY,a,b,availableA,same ▸ touches,fromY,distinct⟩
    have pressure := C.minimal _ _ eligible (Walk.cons inRow.symm (C.walk.drop i))
    simp only [Walk.length_cons,Walk.drop_length] at pressure
    omega
  have eligible : LabelPair attach available C.x z :=
    ⟨zNotX.symm,a,c,availableA,fromX,touches,fun equal=>same equal.symm⟩
  have pressure := C.minimal _ _ eligible ((C.walk.take i).append (Walk.cons inRow Walk.nil))
  simp only [Walk.length_cons,Walk.length_nil,Walk.length_append,Walk.take_length,
    min_eq_left (show i≤C.walk.length by omega)] at pressure
  omega

theorem disjoint_closed_neighborhoods {V : Type u} {K : Type v} {G : SimpleGraph V}
    {attach : V→K→Prop} {available : K→Prop}
    (C : MinimumConnection G attach available) (i j : Nat) (gap : i+3≤j)
    (before : j≤C.walk.length) (z : V)
    (left : z=C.walk.getVert i ∨ G.Adj (C.walk.getVert i) z)
    (right : z=C.walk.getVert j ∨ G.Adj (C.walk.getVert j) z) : False := by
  have inside : i≤C.walk.length := by omega
  rcases left with rfl | left <;> rcases right with equal | right
  · have same := C.path.getVert_injOn inside before equal
    omega
  · let q := (C.walk.take i).append (Walk.cons right.symm (C.walk.drop j))
    have pressure := C.minimal _ _ C.pair q
    simp only [q,Walk.length_cons,Walk.length_append,Walk.take_length,Walk.drop_length,
      min_eq_left inside] at pressure
    omega
  · subst z
    let q := (C.walk.take i).append (Walk.cons left (C.walk.drop j))
    have pressure := C.minimal _ _ C.pair q
    simp only [q,Walk.length_cons,Walk.length_append,Walk.take_length,Walk.drop_length,
      min_eq_left inside] at pressure
    omega
  let q := (C.walk.take i).append (Walk.cons left (Walk.cons right.symm (C.walk.drop j)))
  have pressure := C.minimal _ _ C.pair q
  simp only [q,Walk.length_cons,Walk.length_append,Walk.take_length,Walk.drop_length,
    min_eq_left inside] at pressure
  omega

def physicalGraph {n : Nat} (G : RamseyC12.Graph n) : SimpleGraph (Fin n) where
  Adj := fun x y => G.adj x y=true
  symm := ⟨fun x y edge => by rw [G.symm y x];exact edge⟩
  loopless := ⟨fun x edge => by rw [G.loopless] at edge;cases edge⟩

theorem choose_in_actual_exterior {n r : Nat} (G : RamseyC12.Graph n)
    (f : Fin r→Fin n) (removed : Set (Fin n)) (reserved : Set (Fin r))
    (existsPair : ∃ x y : ↥(removedᶜ),
      LabelPair (fun u j => G.adj u.val (f j)=true) (·∉reserved) x y ∧
      ((physicalGraph G).induce removedᶜ).Reachable x y) :
    Nonempty (MinimumConnection ((physicalGraph G).induce removedᶜ)
      (fun u j=>G.adj u.val (f j)=true) (·∉reserved)) :=
  choose_connection _ _ _ existsPair

#print axioms choose_in_actual_exterior
#print axioms interior_unattached
#print axioms no_neighbor_attachment
#print axioms disjoint_closed_neighborhoods

end Erdos556External.C12ExteriorGeodesic
