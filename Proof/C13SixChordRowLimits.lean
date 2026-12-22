module
import all C13SixLaterFrontierBudget

/-! Christian Hissibini, private. A path to a marked exterior vertex
forbids every return position that would make a shorter ear.
Use both ordinary subpaths and both routes through the actual chord. -/
namespace Erdos556External.C13SixChordRowLimits

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixOffRows C13CliqueSixLongBudget
open C12ShortCircumference (relation)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def distance (a b : Nat) : Nat := a-b+(b-a)

private def between {p : Nat} {s t : Fin n} (P : (relation G).SimplePath p s t) (a b : Fin (p+1)) :
    On (relation G) (distance a.val b.val) (P.vertex a) (P.vertex b) (Interval P (min a b) (max a b)) := by
  by_cases yes : a≤b
  · rw [min_eq_left yes,max_eq_right yes,distance,Nat.sub_eq_zero_of_le (show a.val≤b.val from yes),Nat.zero_add]
    exact segment P a b yes
  have back : b≤a := le_of_lt (lt_of_not_ge yes)
  rw [min_eq_right back,max_eq_left back,distance,Nat.sub_eq_zero_of_le (show b.val≤a.val from back),Nat.add_zero]
  let Q := segment P b a back
  exact ⟨Q.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using Q.contained i.rev⟩

private theorem range_union {p : Nat} {s t : Fin n} (P : (relation G).SimplePath p s t)
    (a b c d : Fin (p+1)) : Interval P a b∪Interval P c d⊆Set.range P.vertex := by
  rintro x (⟨i,_,_,h⟩|⟨i,_,_,h⟩)
  · exact ⟨i,h⟩
  exact ⟨i,h⟩

private theorem ban {W : Finset (Fin n)} (M : Shortest G f 6)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y s : Fin n} {a : Fin 6} {k l : Nat} {i : Fin (M.length+1)}
    (mark : y∈marked G f W) (spoke : G.adj x (M.route.path.vertex i)=true)
    (base : On (relation G) l s (M.route.path.vertex i) (Set.range M.route.path.vertex))
    (anchor : G.adj s (f a)=true) (toMarked : On (relation G) k x y (↑W : Set (Fin n))) :
    l+1+k<6 ∨ M.length≤l+1+k := by
  by_contra! forbidden
  let P := M.route.path
  obtain ⟨b,hb,diff⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 6)).card<(attachments G f y).card by
      have bound := (Finset.mem_filter.mp mark).2
      simp
      omega)
  have distinct : a≠b := (show b≠a by simpa using diff).symm
  have apart : Disjoint (Set.range P.vertex) (↑W : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun z hz hzW=>off z hzW hz)
  let J := connect base toMarked apart ((G.symm _ _).trans spoke)
  have clean (j : Fin (l+1+k+1)) : J.path.vertex j∉Set.range f := by
    rcases J.contained j with ⟨h,eq⟩|h
    · exact eq ▸ M.route.exterior h
    exact out _ h
  have tooShort := M.minimal _ forbidden.1 ⟨s,y,a,b,distinct,anchor,attached hb,J.path,clean⟩
  omega

private def openAt (p k l : Nat) : Prop := l+1+k<6 ∨ p≤l+1+k

private def ordinary (p k i : Nat) : Prop :=
  openAt p k i ∧ openAt p k (p-i)

private def withChord (p k a c i : Nat) : Prop :=
  ordinary p k i ∧
    (i≤a ∨ openAt p k (a+1+distance (p-c) i)) ∧
    (p - c ≤ i ∨ openAt p k (c+1+distance a i))

private instance (p k i : Nat) : Decidable (ordinary p k i) := by unfold ordinary openAt;infer_instance
private instance (p k a c i : Nat) : Decidable (withChord p k a c i) := by unfold withChord openAt;infer_instance

private theorem bare {W : Finset (Fin n)} (M : Shortest G f 6)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y : Fin n} {k : Nat} (mark : y∈marked G f W)
    (toMarked : On (relation G) k x y (↑W : Set (Fin n)))
    {i : Fin (M.length+1)} (spoke : G.adj x (M.route.path.vertex i)=true) : ordinary M.length k i.val := by
  let P := M.route.path
  let A := segment P 0 i (Nat.zero_le _)
  let B := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let on : On (relation G) i.val M.route.x (P.vertex i) (Set.range P.vertex) :=
    ⟨A.path.reframe P.first rfl,fun u=>by obtain ⟨j,_,_,eq⟩ := A.contained u;exact ⟨j,eq⟩⟩
  let fromRight : On (relation G) (M.length-i.val) M.route.y (P.vertex i) (Set.range P.vertex) :=
    ⟨B.path.reverse.reframe P.last rfl,fun u=>by
      obtain ⟨j,_,_,eq⟩ := B.contained u.rev
      exact ⟨j,eq⟩⟩
  exact ⟨ban M out off mark spoke on M.route.first toMarked,
    ban M out off mark spoke fromRight M.route.last toMarked⟩

private theorem through {W : Finset (Fin n)} (M : Shortest G f 6) (long : 11≤M.length)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y : Fin n} {k : Nat} (mark : y∈marked G f W)
    (toMarked : On (relation G) k x y (↑W : Set (Fin n)))
    (a c : Fin 5) (edge : C13CliqueSixChordBudget.touch M long a c)
    {i : Fin (M.length+1)} (spoke : G.adj x (M.route.path.vertex i)=true) :
    withChord M.length k a.val c.val i.val := by
  let P := M.route.path
  let l := C13CliqueSixChordBudget.left M long a
  let r := C13CliqueSixChordBudget.right M c
  have lVal : l.val=a.val := rfl
  have rVal : r.val=M.length-c.val := rfl
  have separated : l.val<r.val := by have := a.isLt;have := c.isLt;omega
  refine ⟨bare M out off mark toMarked spoke,?_,?_⟩
  · by_cases early : i.val≤a.val
    · exact Or.inl early
    have apart : Disjoint (Interval P 0 l) (Interval P (min r i) (max r i)) := by
      apply C13CliqueRestrictedEar.disjoint
      rcases le_total r i with lr|rl
      · simpa [min_eq_left lr] using separated
      simpa [min_eq_right rl,lVal] using (lt_of_not_ge early)
    let A := segment P 0 l (Nat.zero_le _)
    let B := between P r i
    let combined := connect A B apart edge
    let on : On (relation G) (a.val+1+distance (M.length-c.val) i.val) M.route.x (P.vertex i) (Set.range P.vertex) :=
      ⟨combined.path.reframe P.first rfl,fun j=>range_union P _ _ _ _ (combined.contained j)⟩
    exact Or.inr (ban M out off mark spoke on M.route.first toMarked)
  by_cases late : M.length - c.val ≤ i.val
  · exact Or.inl late
  have apart : Disjoint (Interval P r (Fin.last M.length)) (Interval P (min l i) (max l i)) := by
    symm
    apply C13CliqueRestrictedEar.disjoint
    rcases le_total l i with li|il
    · simpa [max_eq_right li,rVal] using (lt_of_not_ge late)
    simpa [max_eq_left il] using separated
  let A := segment P r (Fin.last M.length) (Nat.le_of_lt_succ r.isLt)
  let back : On (relation G) (M.length-r.val) (P.vertex (Fin.last M.length)) (P.vertex r)
      (Interval P r (Fin.last M.length)) :=
    ⟨A.path.reverse,fun j=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using A.contained j.rev⟩
  let B := between P l i
  let combined := connect back B apart ((G.symm _ _).trans edge)
  have inv : M.length-r.val=c.val := by have := c.isLt;omega
  let on : On (relation G) (c.val+1+distance a.val i.val) M.route.y (P.vertex i) (Set.range P.vertex) := by
    rw [←inv]
    exact ⟨combined.path.reframe P.last rfl,fun j=>range_union P _ _ _ _ (combined.contained j)⟩
  exact Or.inr (ban M out off mark spoke on M.route.last toMarked)

def contactCap (t k : Nat) : Nat :=
  ([[4,6,6,4,2],[4,6,4,2,0],[4,5,4,1,0],[4,6,2,0,0],[4,3,1,0,0],[2,2,0,0,0]] :
    List (List Nat))[t]?.getD [] |>.getD k 0

private theorem bare_count : ∀ p : Fin 13,11≤p.val → ∀ k : Fin 5,
    (Finset.range (p.val+1) |>.filter (ordinary p.val k.val)).card≤contactCap 0 k.val := by decide +kernel

private theorem chord_count : ∀ p : Fin 13,11≤p.val → ∀ k a c : Fin 5,a.val+c.val≤4 →
    (Finset.range (p.val+1) |>.filter (withChord p.val k.val a.val c.val)).card≤contactCap (a.val+c.val+1) k.val := by
  decide +kernel

theorem paid {W : Finset (Fin n)} (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y : Fin n} (k : Fin 5) (mark : y∈marked G f W)
    (toMarked : On (relation G) k.val x y (↑W : Set (Fin n))) :
    (slots M x).card≤contactCap 0 k.val ∧
    ∀ a c : Fin 5,a.val+c.val≤4→C13CliqueSixChordBudget.touch M long a c →
    (slots M x).card≤contactCap (a.val+c.val+1) k.val := by
  constructor
  · apply le_trans (Finset.card_le_card (t:=(Finset.range (M.length+1)).filter (ordinary M.length k.val)) ?_)
      (bare_count ⟨M.length,by omega⟩ long k)
    intro z hz
    obtain ⟨i,rfl,spoke⟩ := (witnessed M x z).mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,bare M out off mark toMarked spoke⟩
  intro a c low edge
  apply le_trans (Finset.card_le_card (t:=(Finset.range (M.length+1)).filter (withChord M.length k.val a.val c.val)) ?_)
    (chord_count ⟨M.length,by omega⟩ long k a c low)
  intro z hz
  obtain ⟨i,rfl,spoke⟩ := (witnessed M x z).mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,through M long out off mark toMarked a c edge spoke⟩

#print axioms paid
end Erdos556External.C13SixChordRowLimits
