module
import all Odd35LocalRoute

namespace Erdos556External.Odd29P10NoTouch
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

private def edge (hit : Fin 4) : Option (Fin 4)→Option (Fin 4)→Prop
  | some a,some b => a+1=b ∨ b+1=a
  | none,some a | some a,none => a=hit
  | none,none => False

private instance (hit : Fin 4) (a b : Option (Fin 4)) : Decidable (edge hit a b) := by
  cases a <;> cases b <;> unfold edge <;> infer_instance

private def reach (distance : Fin 6) : Nat := min distance.val 4

private def order (distance : Fin 6) (hit : Fin 4) (forward : Bool) : List (Option (Fin 4)) :=
  let rows := (List.range (reach distance)).map fun i=>some (Fin.ofNat 4 (hit.val+5+i-reach distance))
  if forward then rows++[none] else none::rows.reverse

private def Certified (distance : Fin 6) (hit : Fin 4) (forward : Bool) : Prop :=
  let r := reach distance
  let route := order distance hit forward
  route.length=r+1 ∧ r≤distance.val ∧ distance.val≤r+1 ∧ Chain none route (edge hit) ∧
  ∃ q : Fin 4, atIndex none route 0=(if forward then some q else none) ∧
    atIndex none route r=(if forward then none else some q)

private instance (distance : Fin 6) (hit : Fin 4) (forward : Bool) :
    Decidable (Certified distance hit forward) := by unfold Certified; infer_instance

private theorem all_certified : ∀ (d : Fin 6),d≠0 → ∀ (a : Fin 4) (f : Bool), Certified d a f := by decide +kernel

private theorem near_anchor :
    ∀ i : Fin 11,∃ j : Fin 11,(j=0 ∨ j=5 ∨ j=10) ∧
      ((i.val < j.val ∧ j.val ≤ i.val+5) ∨ (j.val < i.val ∧ i.val ≤ j.val+5)) := by
  intro i
  by_cases zero : i=0
  · subst i
    exact ⟨5,Or.inr (Or.inl rfl),Or.inl ⟨by decide,by decide⟩⟩
  have positive : 0 < i.val := by
    by_contra! h
    exact zero (Fin.ext (by change i.val=0;omega))
  by_cases lower : i.val≤5
  · exact ⟨0,Or.inl rfl,Or.inr ⟨positive,lower⟩⟩
  have bound := i.isLt
  exact ⟨5,Or.inr (Or.inl rfl),Or.inr ⟨by change 5 < i.val;omega,by change i.val≤10;omega⟩⟩

theorem no_touch {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 11) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (perm : Fin 4 ≃ Fin 4) (cycle : ∀ j,G.Adj (Q.vertex (perm j)) (Q.vertex (perm (j+1))))
    (anchors : ∀ i : Fin 11,i=0 ∨ i=5 ∨ i=10 → ∀ q,G.Adj (Q.vertex q) (P.vertex i))
    (z : Exterior P Q apart) (hits : ∃ q,G.Adj (Q.vertex q) z.val.val) (i : Fin 11) :
    ¬G.Adj (P.vertex i) z.val.val := by
  intro touches
  obtain ⟨q,hq⟩ := hits
  let hit := perm.symm q
  let label (a : Option (Fin 4)) : V := a.elim z.val.val (fun j=>Q.vertex (perm j))
  have offLabel (a : Fin 4) : Q.vertex (perm a)≠z.val.val :=
    fun equal=>z.property _ (Subtype.ext equal)
  have once : Function.Injective label := by
    intro a b same
    cases a <;> cases b
    · rfl
    · exact (offLabel _ same.symm).elim
    · exact (offLabel _ same).elim
    exact congrArg some (perm.injective (Q.injective same))
  have away (j : Fin 11) (k : Option (Fin 4)) : P.vertex j≠label k := by
    cases k
    · exact z.val.property j
    exact apart j _
  have hitEdge : G.Adj (Q.vertex (perm hit)) z.val.val := by
    simpa [hit] using hq
  have wire (a b : Option (Fin 4)) (e : edge hit a b) : G.Adj (label a) (label b) := by
    cases a with
    | none =>
      cases b with
      | none => exact e.elim
      | some b =>
        change b=hit at e
        subst b
        exact hitEdge.symm
    | some a =>
      cases b with
      | none =>
        change a=hit at e
        subst a
        exact hitEdge
      | some b =>
        rcases e with first|last
        · rw [←first]
          exact cycle a
        rw [←last]
        exact (cycle b).symm
  obtain ⟨j,hj,near⟩ := near_anchor i
  have left (a b : Fin 11) (ordered : a.val < b.val) (near : b.val≤a.val+5)
      (cross : Bool)
      (enter : ∀ q' : Fin 4, G.Adj (P.vertex a) (label (if cross then some q' else none)))
      (leave : ∀ q' : Fin 4, G.Adj (label (if cross then none else some q')) (P.vertex b)) : False := by
    let d : Fin 6 := ⟨b.val-a.val,by omega⟩
    have pos : d≠0 := fun eq=>by
      have equal := congrArg Fin.val eq
      change b.val-a.val=0 at equal
      omega
    obtain ⟨size,lo,hi,check,q',first,last⟩ := all_certified d pos hit cross
    obtain ⟨D,tags⟩ := carrier G label once none (order d hit cross) (edge hit) check wire (reach d) size
    have fresh (u : Fin 11) (v : Fin (reach d+1)) : P.vertex u≠D.vertex v := by
      rw [tags]
      exact away u _
    have start : G.Adj (P.vertex a) (D.vertex ⟨0,by omega⟩) := by
      rw [tags]
      change G.Adj (P.vertex a) (label (atIndex none (order d hit cross) 0))
      rw [first]
      exact enter q'
    have stop : G.Adj (D.vertex ⟨reach d,by omega⟩) (P.vertex b) := by
      rw [tags]
      change G.Adj (label (atIndex none (order d hit cross) (reach d))) (P.vertex b)
      rw [last]
      exact leave q'
    change reach d≤b.val-a.val at lo
    change b.val-a.val≤reach d+1 at hi
    exact standard (bridge_detour P D fresh a b ordered (by omega) (by omega) start stop)
  rcases near with ⟨ordered,close⟩|⟨ordered,close⟩
  · exact left i j ordered close false (fun _=>touches) (fun r=>(anchors j hj (perm r)))
  exact left j i ordered close true (fun r=>(anchors j hj (perm r)).symm) (fun _=>touches.symm)

#print axioms no_touch
end Erdos556External.Odd29P10NoTouch
