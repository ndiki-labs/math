module
public meta import Lean.PrivateName
import all C13StabilityRecruitment

/-! Christian Hissibini, private. A path along the rest of a longest rim
excludes a separating edge on the rim. A disjoint component would give a
longer cycle through both ends of the edge. -/
namespace Erdos556External.C13RimEdgeSafe

open SimpleGraph C13StabilityRecruitment
open C13StabilitySeparator (AfterCut)
set_option autoImplicit false

macro "stablePath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13F0Stable name.getId))

private theorem reaches_attachment {V : Type} (G : SimpleGraph V) (x y : V) (xy : x≠y)
    (deletion : DeletionConnected G) (w : ↥(({x,y} : Set V)ᶜ)) :
    ∃ a : ↥(({x,y} : Set V)ᶜ), (AfterCut G x y).Reachable w a ∧ G.Adj a.val y := by
  let S := ↥(({x,y} : Set V)ᶜ)
  let H := G.induce ({x}ᶜ : Set V)
  let J := AfterCut G x y
  let Y : ↥({x}ᶜ : Set V) := ⟨y,xy.symm⟩
  let put (v : ↥({x}ᶜ : Set V)) (free : v≠Y) : S :=
    ⟨v.val,by
      intro member
      rcases (Set.mem_insert_iff.mp member) with atX | atY
      · exact v.property atX
      exact free (Subtype.ext atY)⟩
  have show_path {a b : ↥({x}ᶜ : Set V)} (path : H.Walk a b) :
      ∀ (free : a≠Y), b=Y → ∃ z : S,J.Reachable (put a free) z ∧ G.Adj z.val y := by
    induction path with
    | nil =>
      intro free yes
      exact (free yes).elim
    | @cons a v b edge tail ih =>
      intro free yes
      by_cases hit : v=Y
      · have e : H.Adj a Y := hit ▸ edge
        exact ⟨put a free,Reachable.refl _,e⟩
      obtain ⟨z,reach,edgeZ⟩ := ih hit yes
      have first : J.Adj (put a free) (put v hit) := edge
      exact ⟨z,first.reachable.trans reach,edgeZ⟩
  let W : ↥({x}ᶜ : Set V) := ⟨w.val,fun eq=>w.property (Set.mem_insert_iff.mpr (Or.inl eq))⟩
  have free : W≠Y := fun equal=>w.property (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val equal)))
  obtain ⟨path⟩ := deletion x W Y
  obtain ⟨z,reach,edge⟩ := show_path path free rfl
  exact ⟨z,reach,edge⟩

private theorem reachable_member {V : Type} {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (z : V) (member : z∈P.support) : G.Reachable a z := by
  induction P with
  | nil =>
    simp only [Walk.support_nil,List.mem_singleton] at member
    subst z
    exact Reachable.refl _
  | @cons u v w edge tail ih =>
    rcases List.mem_cons.mp member with rfl|later
    · exact Reachable.refl _
    exact edge.reachable.trans (ih later)

theorem connected_after_rim_ends {V : Type} (G : SimpleGraph V) (x y : V) (xy : x≠y)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (body : G.Walk y x) (simple : body.IsPath) (long : 11≤body.length)
    (root : ↥(({x,y} : Set V)ᶜ))
    (along : ∀ v : ↥(({x,y} : Set V)ᶜ),v.val∈body.support → (AfterCut G x y).Reachable v root) :
    (AfterCut G x y).Connected := by
  classical
  let S := ↥(({x,y} : Set V)ᶜ)
  let J := AfterCut G x y
  let : Nonempty S := ⟨root⟩
  have reachRoot (w : S) : J.Reachable w root := by
    by_contra disconnected
    obtain ⟨b,hb,byEdge⟩ := reaches_attachment G x y xy deletion w
    let reverseCut (u : S) : ↥(({y,x} : Set V)ᶜ) := ⟨u.val,by simpa [Set.pair_comm] using u.property⟩
    obtain ⟨a',ha',axEdge⟩ := reaches_attachment G y x xy.symm deletion (reverseCut w)
    let a : S := ⟨a'.val,by simpa [Set.pair_comm] using a'.property⟩
    let move : AfterCut G y x →g J :=
      ⟨fun u=>⟨u.val,by simpa [Set.pair_comm] using u.property⟩,fun edge=>edge⟩
    have ha : J.Reachable w a := by
      obtain ⟨walk⟩ := ha'
      exact (walk.map move).reachable
    obtain ⟨inside⟩ := ha.symm.trans hb
    let Q := inside.bypass
    have qPath : Q.IsPath := inside.bypass_isPath
    let embed : J →g G := ⟨Subtype.val,fun edge=>edge⟩
    let R := Q.map embed
    have rPath : R.IsPath := (Walk.isPath_map_iff_of_injective (f:=embed) Subtype.val_injective).2 qPath
    let last : G.Walk b.val y := .cons byEdge (.nil)
    let E : G.Walk x y := .cons axEdge.symm (R.append last)
    have support : E.support=x::(R.support++[y]) := by simp [E,last,Walk.support_append]
    have clean {v : V} (member : v∈R.support) : v≠x ∧ v≠y := by
      rw [Walk.support_map,List.mem_map] at member
      obtain ⟨u,_,rfl⟩ := member
      exact ⟨fun eq=>u.property (Set.mem_insert_iff.mpr (Or.inl eq)),fun eq=>u.property (Set.mem_insert_iff.mpr (Or.inr eq))⟩
    have ePath : E.IsPath := by
      rw [Walk.isPath_def,support,List.nodup_cons,List.nodup_append']
      refine ⟨?_,rPath.support_nodup,by simp,List.disjoint_left.mpr ?_⟩
      · simp only [List.mem_append,List.mem_singleton,not_or]
        exact ⟨fun h=>(clean h).1 rfl,xy⟩
      intro z inR same
      simp only [List.mem_singleton] at same
      exact (clean inR).2 same
    have bodyApart {v : V} (member : v∈R.support) : v∉body.support := by
      intro inBody
      rw [Walk.support_map,List.mem_map] at member
      obtain ⟨u,onQ,equal⟩ := member
      have arrives : J.Reachable w u := ha.trans (reachable_member Q u onQ)
      change u.val=v at equal
      exact disconnected (arrives.trans (along u (by rwa [equal])))
    have intersect : E.support.tail.Disjoint body.support.tail := by
      apply List.disjoint_left.mpr
      intro v inE inBody
      rw [support,List.tail_cons,List.mem_append,List.mem_singleton] at inE
      rcases inE with visited|rfl
      · exact bodyApart visited (List.mem_of_mem_tail inBody)
      exact (stablePath% Erdos556External.C13F0Stable.start_excluded) body simple xy.symm inBody
    have sizeE : E.length=Q.length+2 := by simp [E,R,last,Walk.length_append,Walk.length_map]
    have cycle := ePath.isCycle_append simple intersect (by omega)
    have bound := ceiling (E.append body) cycle
    rw [Walk.length_append] at bound
    omega
  exact ⟨fun u v=>(reachRoot u).trans (reachRoot v).symm⟩

private theorem interior_reachable {V : Type} {G : SimpleGraph V} {y a b : V}
    (P : G.Walk a b) (simple : P.IsPath) (avoids : y∉P.support)
    (aFree : a∉({b,y} : Set V)) {v : ↥(({b,y} : Set V)ᶜ)} (member : v.val∈P.support) :
    (AfterCut G b y).Reachable ⟨a,aFree⟩ v := by
  induction P with
  | nil => exact (aFree (Set.mem_insert_iff.mpr (Or.inl rfl))).elim
  | @cons u w endpoint edge tail ih =>
    rcases List.mem_cons.mp member with atFirst | later
    · have eq : (⟨u,aFree⟩ : ↥(({endpoint,y} : Set V)ᶜ))=v := Subtype.ext atFirst.symm
      exact eq ▸ Reachable.refl _
    have tailPath := simple.of_cons
    have tailAvoid : y∉tail.support := fun h=>avoids (List.mem_cons_of_mem _ h)
    have wNotEnd : w≠endpoint := by
      intro same
      subst w
      have empty := (tailPath.nil_iff_eq).mpr rfl
      cases tail with
      | nil => exact v.property (Set.mem_insert_iff.mpr (Or.inl (List.mem_singleton.mp later)))
      | cons e rest => cases empty
    have wFree : w∉({endpoint,y} : Set V) := by
      intro included
      rcases Set.mem_insert_iff.mp included with first | second
      · exact wNotEnd first
      exact tailAvoid ((Set.mem_singleton_iff.mp second).symm ▸ tail.start_mem_support)
    have step : (AfterCut G endpoint y).Adj ⟨u,aFree⟩ ⟨w,wFree⟩ := edge
    exact step.reachable.trans (ih tailPath tailAvoid wFree later)

theorem rim_ends_not_cut {V : Type} (G : SimpleGraph V) (x y : V) (xy : x≠y)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (body : G.Walk y x) (simple : body.IsPath) (long : 11≤body.length) :
    (AfterCut G x y).Connected := by
  cases body with
  | nil => exact (xy rfl).elim
  | @cons _ z _ first tail =>
    have tailPath := simple.of_cons
    have tailAvoid : y∉tail.support := (List.nodup_cons.mp simple.support_nodup).1
    have zNeX : z≠x := by
      intro same
      subst z
      have empty := tailPath.nil_iff_eq.mpr rfl
      cases tail with
      | nil => simp at long
      | cons e rest => cases empty
    have zFree : z∉({x,y} : Set V) := by
      intro included
      rcases Set.mem_insert_iff.mp included with first | second
      · exact zNeX first
      exact (G.irrefl (show G.Adj y y from (Set.mem_singleton_iff.mp second) ▸ first))
    refine connected_after_rim_ends G x y xy deletion ceiling (.cons first tail) simple long ⟨z,zFree⟩ ?_
    intro v member
    rcases List.mem_cons.mp member with root | later
    · exact (v.property (Set.mem_insert_iff.mpr (Or.inr root))).elim
    exact (interior_reachable tail tailPath tailAvoid zFree later).symm

#print axioms rim_ends_not_cut
#print axioms connected_after_rim_ends
end Erdos556External.C13RimEdgeSafe
