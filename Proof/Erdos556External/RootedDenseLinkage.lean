module
import all Erdos556External.DensePrescribedEndsCore
import all Erdos556External.RootedPathByDegree
import all Erdos556External.TwoTerminalRoutes
import all Erdos556External.PanconnectedByDeletion

/-! Christian Hissibini. Join two actual disjoint connectors to a
path of the target length in the induced dense core. A connector may
be empty when its prescribed root already lies in the core. -/
namespace Erdos556External.RootedDenseLinkage

open SimpleGraph Erdos556.OddWindows SeparatorGeometry DensePrescribedEndsCore
set_option autoImplicit false
universe u

private theorem walk_of_indices {V : Type u} {G : SimpleGraph V} {q : Nat}
    (P : Path G.Adj (q+1)) :
    ∃ w : G.Walk (P.vertex ⟨0,by omega⟩) (P.vertex ⟨q,by omega⟩),
      w.length=q ∧ w.support=List.ofFn P.vertex := by
  induction q with
  | zero =>
    refine ⟨Walk.nil,rfl,?_⟩
    simp [List.ofFn_succ]
  | succ q ih =>
    let tail : Path G.Adj (q+1) :=
      ⟨fun i => P.vertex i.succ,fun _ _ h => Fin.succ_injective _ (P.injective h),
        fun i => P.step ⟨i.val+1,by have := i.isLt;omega⟩⟩
    obtain ⟨w,amount,vertices⟩ := ih tail
    have edge : G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex ⟨1,by omega⟩) := P.step ⟨0,by omega⟩
    refine ⟨Walk.cons edge w,?_,?_⟩
    · rw [Walk.length_cons,amount]
    · rw [Walk.support_cons,vertices]
      exact List.ofFn_succ.symm

private theorem walk_of_component {V : Type u} {G : SimpleGraph V} {a b : V} {q : Nat}
    (P : ComponentPath G q a b) : ∃ w : G.Walk a b,w.IsPath ∧ w.length=q := by
  obtain ⟨w,amount,vertices⟩ := walk_of_indices P.path
  refine ⟨w.copy P.starts P.ends,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_copy,vertices]
    exact List.nodup_ofFn_ofInjective P.path.injective
  · simpa only [Walk.length_copy] using amount

private theorem simplex_copy {V : Type u} {G : SimpleGraph V} {a b x y : V}
    (P : G.Walk a b) (simple : P.IsPath) (first : a=x) (last : b=y) :
    (P.copy first last).IsPath := by
  rw [Walk.isPath_def,Walk.support_copy]
  exact simple.support_nodup

/-- A quadratic surplus in a graph which stays connected after a
single deletion supplies a long path between any two given ends. -/
theorem rooted {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (robust : RootedPathByDegree.Robust G) {x y : V} (different : x≠y) {length : Nat}
    (long : 4≤length) (dense : (Fintype.card V+2)^2+length^2<4*G.edgeFinset.card) :
    ∃ p : G.Walk x y,p.IsPath ∧ length≤p.length := by
  classical
  obtain ⟨C⟩ := DensePrescribedEndsCore.recruit G dense
  letI : Fintype C.carrier := C.finite
  let S : Finset V := Finset.univ.image C.embed
  let T : Finset V := {x,y}
  have ample : 2≤S.card := by
    have card : S.card=Fintype.card C.carrier := by
      simp [S,Finset.card_image_of_injective _ C.embed.injective]
    have ready := C.room
    omega
  have two : T.card=2 := by simp [T,different,Ne.symm different]
  obtain ⟨a,b,contacts,onceA,onceB,membership,disjoint⟩ :=
    TwoTerminalRoutes.recruit G 2 (fun D few => robust D (by omega)) T S (by omega) ample
  have selected : ∃ i j : Fin 2,i≠j ∧ a i=x ∧ a j=y := by
    have first : a 0=x ∨ a 0=y := by simpa [T] using (membership 0).1
    have last : a 1=x ∨ a 1=y := by simpa [T] using (membership 1).1
    have distinct : a 0≠a 1 := fun h => (by decide : (0 : Fin 2)≠1) (onceA h)
    rcases first with x0|y0 <;> rcases last with x1|y1
    · exact False.elim (distinct (x0.trans x1.symm))
    · exact ⟨0,1,by decide,x0,y1⟩
    · exact ⟨1,0,by decide,x1,y0⟩
    · exact False.elim (distinct (y0.trans y1.symm))
  obtain ⟨i,j,ij,xAt,yAt⟩ := selected
  obtain ⟨u,_,uImage⟩ := Finset.mem_image.1 (membership i).2.1
  obtain ⟨v,_,vImage⟩ := Finset.mem_image.1 (membership j).2.1
  have distinct : u≠v := fun h =>
    ij (onceB (uImage.symm.trans ((congrArg C.embed h).trans vImage)))
  let A := G.comap C.embed
  have stock : 5≤Fintype.card C.carrier := by have := C.room;omega
  obtain ⟨interior⟩ := PanconnectedByDeletion.prescribed_path A stock C.minimum distinct
    (q := length) (by omega) C.room
  obtain ⟨original,originalSimple,originalLength⟩ := walk_of_component interior
  let lift : A →g G := {toFun := C.embed,map_rel' := fun h => h}
  let body : G.Walk (C.embed u) (C.embed v) := original.map lift
  have bodySimple : body.IsPath := by
    change (original.map lift).IsPath
    rw [Walk.isPath_def,Walk.support_map]
    exact List.Nodup.map (show Function.Injective lift from C.embed.injective)
      originalSimple.support_nodup
  have bodyInside {w : V} (visited : w∈body.support) : w∈S := by
    change w∈(original.map lift).support at visited
    rw [Walk.support_map,List.mem_map] at visited
    obtain ⟨z,_,rfl⟩ := visited
    exact Finset.mem_image.2 ⟨z,Finset.mem_univ _,rfl⟩
  let left : G.Walk x (C.embed u) := (contacts i).copy xAt uImage.symm
  let right : G.Walk (C.embed v) y := ((contacts j).copy yAt vImage.symm).reverse
  have leftSimple : left.IsPath := simplex_copy (contacts i) (membership i).2.2.1 xAt uImage.symm
  have rightSimple : right.IsPath :=
    (Walk.isPath_reverse_iff _).2 (simplex_copy (contacts j) (membership j).2.2.1 yAt vImage.symm)
  have leftSupport : left.support=(contacts i).support := Walk.support_copy _ _ _
  have rightSupport : right.support=(contacts j).support.reverse := by
    simp [right]
  have firstMeet (w : V) (leftW : w∈left.support) (innerW : w∈body.support) : w=C.embed u := by
    rw [leftSupport] at leftW
    exact ((membership i).2.2.2.2 w leftW (bodyInside innerW)).trans uImage.symm
  let start := left.append body
  have startSimple : start.IsPath := RootedWalkJoin.append_simple left body leftSimple bodySimple firstMeet
  have lastMeet (w : V) (visit : w∈start.support) (endVisit : w∈right.support) : w=C.embed v := by
    have rightW : w∈(contacts j).support := by simpa only [rightSupport,List.mem_reverse] using endVisit
    change w∈(left.append body).support at visit
    rw [Walk.support_append,List.mem_append] at visit
    rcases visit with onLeft|inTail
    · rw [leftSupport] at onLeft
      exact False.elim (disjoint i j ij w onLeft rightW)
    have inner : w∈body.support := List.mem_of_mem_tail inTail
    exact ((membership j).2.2.2.2 w rightW (bodyInside inner)).trans vImage.symm
  refine ⟨start.append right,RootedWalkJoin.append_simple start right startSimple rightSimple lastMeet,?_⟩
  have actual : body.length=length := by simpa only [body,Walk.length_map] using originalLength
  rw [Walk.length_append,show start.length=left.length+body.length by simp [start],actual]
  omega

#check rooted
#print axioms rooted

end Erdos556External.RootedDenseLinkage
