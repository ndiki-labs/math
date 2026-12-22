module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13SixRichRim

/-! Christian Hissibini, private. A finite family of cyclic orders suffices
for at most three missing edges of a six-vertex induced graph. -/
namespace Erdos556External.C13SixTwelveRim

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets
open C12ShortCircumference (relation edge_count)
open RamseyC9 (cycleStep)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def orders : Fin 13→Fin 6→Fin 6 :=
  ![![0,1,2,3,4,5],![0,2,4,1,5,3],![0,1,3,5,2,4],![0,2,3,1,5,4],![0,3,4,1,2,5],![0,1,4,5,2,3],![0,2,1,5,3,4],![0,2,4,3,1,5],![0,4,2,1,3,5],![0,1,3,5,4,2],![0,1,5,3,2,4],![0,2,5,3,1,4],![0,3,1,5,2,4]]

private def pair (x y : Fin 6) : Fin 6 × Fin 6 := if x.val<y.val then (x,y) else (y,x)

private theorem distinct : ∀ i,Function.Injective (orders i) := by decide +kernel

private theorem covered : ∀ a b c : Fin 6 × Fin 6,∃ i,∀ j,
    pair (orders i j) (orders i (cycleStep j 1))≠a ∧
    pair (orders i j) (orders i (cycleStep j 1))≠b ∧
    pair (orders i j) (orders i (cycleStep j 1))≠c := by decide +kernel

macro "richCoverTwo%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRichRim
    `Erdos556External.C13SixRichRim.cover_two))

private theorem cover_three {V : Type*} [DecidableEq V] [Nonempty V] (S : Finset V) (small : S.card≤3) :
    ∃ a b c : V,S⊆{a,b,c} := by
  classical
  by_cases none : S=∅
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨a,a,a,by simp [none]⟩
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr none
  have count := Finset.card_erase_add_one ha
  obtain ⟨b,c,covered⟩ := (richCoverTwo%) (S.erase a) (by omega)
  refine ⟨a,b,c,?_⟩
  rw [←Finset.insert_erase ha]
  exact Finset.insert_subset_insert a covered

theorem has_rim (G : Graph 6) (many : 12≤G.edgeCount) : Nonempty (Rim G 6) := by
  classical
  let U := (RamseyC9.edgePairs 6).toFinset
  let D := U.filter (fun p=>¬G.adj p.1 p.2=true)
  have count : U.card=15 := by decide +kernel
  have member (x y : Fin 6) (ne : x≠y) : pair x y∈U := by
    have check : ∀ x y : Fin 6,x≠y→pair x y∈(RamseyC9.edgePairs 6).toFinset := by decide +kernel
    exact check x y ne
  have edges : G.edgeCount=(U.filter (fun p=>G.adj p.1 p.2=true)).card := by
    change ((RamseyC9.edgePairs 6).filter (fun ij=>G.adj ij.1 ij.2)).length=_
    have nodup : (RamseyC9.edgePairs 6).Nodup := by decide +kernel
    rw [←List.toFinset_card_of_nodup (nodup.filter _),List.toFinset_filter]
  have split := Finset.card_filter_add_card_filter_not (s:=U) (fun p=>G.adj p.1 p.2=true)
  change (U.filter (fun p=>G.adj p.1 p.2=true)).card+D.card=U.card at split
  have small : D.card≤3 := by omega
  obtain ⟨a,b,c,sub⟩ := cover_three D small
  obtain ⟨i,cert⟩ := covered a b c
  refine ⟨⟨⟨orders i,distinct i⟩,?_⟩⟩
  intro x y next
  have advance : cycleStep x 1=y := Fin.ext next.symm
  have unequal : orders i x≠orders i y := by
    rw [←advance]
    intro eq
    have val := congrArg Fin.val (distinct i eq)
    change x.val=(x.val+1)%6 at val
    have fit := x.isLt
    omega
  have term : pair (orders i x) (orders i y)∉D := by
    intro missing
    have both := cert x
    rw [advance] at both
    have forbidden : pair (orders i x) (orders i y)∈({a,b,c}:Finset (Fin 6×Fin 6)) := sub missing
    simp only [Finset.mem_insert,Finset.mem_singleton] at forbidden
    exact forbidden.elim both.1 (fun h=>h.elim both.2.1 both.2.2)
  have real : G.adj (pair (orders i x) (orders i y)).1 (pair (orders i x) (orders i y)).2=true := by
    by_contra absent
    exact term (Finset.mem_filter.mpr ⟨member _ _ unequal,absent⟩)
  unfold pair at real
  split at real
  · exact real
  exact (G.symm _ _).trans real

theorem start {n : Nat} (G : Graph n) (S : Finset (Fin n)) (size : S.card=6)
    (many : 12≤G.edgeCountIn S.toList) {x : Fin n} (hx : x∈S) :
    ∃ y∈S,Nonempty (On (relation G) 5 x y (↑S : Set (Fin n))) := by
  classical
  let e := (finCongr size.symm).trans S.equivFin.symm
  let tag : Fin 6 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  let F := G.induced tag tag.injective
  have within (i : Fin 6) : tag i∈S := (e i).property
  have order : ((List.finRange 6).map tag).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) S.nodup_toList).mpr
    intro z
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact ⟨fun ⟨i,eq⟩=>eq ▸ within i,fun hz=>⟨e.symm ⟨z,hz⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩⟩
  have money := G.edgeCountIn_induced tag tag.injective (List.finRange 6)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at money
  obtain ⟨R⟩ := has_rim F (by exact money.symm ▸ many)
  have cover : Function.Surjective R.vertices :=
    Finite.surjective_of_injective R.vertices.injective
  let i := e.symm ⟨x,hx⟩
  have val : tag i=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  obtain ⟨j,hj⟩ := cover i
  let last := cycleStep j 5
  obtain ⟨P⟩ := C13PathsOnDisjointSets.rim F R (by decide : 5<6) (Or.inl (rfl : cycleStep j 5=last))
  let lifted : (relation G).SimplePath 5 (tag (R.vertices j)) (tag (R.vertices last)) :=
    ⟨tag∘P.path.vertex,tag.injective.comp P.path.injective,congrArg tag P.path.first,
      congrArg tag P.path.last,P.path.consecutive⟩
  have here : tag (R.vertices j)=x := (congrArg tag hj).trans val
  exact ⟨tag (R.vertices last),within _,⟨⟨lifted.reframe here rfl,fun t=>within (P.path.vertex t)⟩⟩⟩

#print axioms start
end Erdos556External.C13SixTwelveRim
