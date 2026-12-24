module
public meta import Lean.PrivateName
import all C13BipartiteNinePath

/-! Christian Hissibini, private. The edge count in the actual terminal bipartite graph forces a simple
path of length at least twice its minimum-degree bound minus one. -/
namespace Erdos556External.C13BipartiteLongPath

open RamseyC12
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem core {n : Nat} (G : Graph n) (d : Nat) (S : List (Fin n))
    (distinct : S.Nodup) (dense : d*S.length<G.edgeCountIn S) :
    ∃ T : List (Fin n),T.Nodup ∧ (∃ x,x∈T) ∧ ∀ x∈T,d+1≤G.degreeIn T x := by
  classical
  by_cases small : ∃ x∈S,G.degreeIn S x≤d
  · obtain ⟨x,hx,low⟩ := small
    have ledger := G.edgeCountIn_erase hx
    have length := List.length_erase_of_mem hx
    have positive : 0<S.length := by
      cases S with
      | nil => simp at hx
      | cons a rest => simp
    have bill : d*S.length=d*(S.erase x).length+d := by
      rw [←Nat.mul_succ]
      exact congrArg (fun k=>d*k) (by omega)
    exact core G d (S.erase x) (distinct.erase x) (by omega)
  have nonempty : ∃ x,x∈S := by
    cases same : S with
    | nil => simp [same,Graph.edgeCountIn] at dense
    | cons a rest => exact ⟨a,List.mem_cons_self⟩
  refine ⟨S,distinct,nonempty,?_⟩
  intro x hx
  exact Nat.le_of_not_gt (fun h=>small ⟨x,hx,by omega⟩)
termination_by S.length
decreasing_by
  have length := List.length_erase_of_mem hx
  have positive : 0<S.length := by
    cases S with
    | nil => simp at hx
    | cons x tail => simp
  omega

macro "existingAlternation%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteNinePath name.getId))

theorem recruit {n : Nat} (G : Graph n) (part : Fin n→Bool) (d : Nat)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y) (dense : d*n<G.edgeCount) :
    ∃ P : List (Fin n),P.length=2*d+2 ∧ P.Nodup ∧ P.IsChain (fun x y=>G.adj x y=true) := by
  classical
  obtain ⟨T,tDistinct,available,minimum⟩ := core G d (List.finRange n) (List.nodup_finRange n)
    (by rw [List.length_finRange,Graph.edgeCountIn_finRange];exact dense)
  obtain ⟨first,firstAt⟩ := available
  have extend (k : Nat) (fit : k≤2*d+1) :
      ∃ Q : List (Fin n),Q.length=k+1 ∧ Q.Nodup ∧ Q.IsChain (fun x y=>G.adj x y=true) ∧ Q⊆T := by
    induction k with
    | zero =>
      refine ⟨[first],rfl,by simp,by simp,?_⟩
      intro x hx
      exact (List.mem_singleton.mp hx).symm ▸ firstAt
    | succ k ih =>
      obtain ⟨Q,length,distinct,links,inside⟩ := ih (by omega)
      cases Q with
      | nil => simp at length
      | cons a rest =>
        let P := a::rest
        have aInside := inside List.mem_cons_self
        have aDegree := minimum a aInside
        have alternating : P.IsChain (fun x y=>part x≠part y) :=
          links.imp (fun x y edge=>proper x y edge)
        have parity := (existingAlternation% Erdos556External.C13BipartiteNinePath.alternation) part a rest alternating
        change ((P.filter (fun x=>decide (part x≠part a))).length)≤P.length/2 at parity
        change P.length=k+1 at length
        let near := T.filter (fun b=>G.adj a b)
        have many : d+1≤near.length := by
          change d+1<=(T.filter (fun b=>G.adj a b)).length
          rwa [←List.countP_eq_length_filter]
        have new : ∃ x∈near,x∉P := by
          by_contra! absent
          have subset : near⊆P.filter (fun b=>decide (part b≠part a)) := by
            intro y hy
            have edge : G.adj a y=true := (List.mem_filter.mp hy).2
            exact List.mem_filter.mpr ⟨absent y hy,by simpa using (proper a y edge).symm⟩
          have estimate := (List.Nodup.length_le_of_subset (tDistinct.filter (fun b=>G.adj a b))) subset
          change near.length≤_ at estimate
          omega
        obtain ⟨x,hx,fresh⟩ := new
        obtain ⟨whereX,edge⟩ := List.mem_filter.mp hx
        have joins : G.adj x a=true := (G.symm x a).trans edge
        refine ⟨x::P,by rw [List.length_cons,length],?_ ,
          List.isChain_cons_cons.mpr ⟨joins,links⟩,?_⟩
        · exact List.nodup_cons.mpr ⟨fresh,distinct⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|old
        · exact whereX
        exact inside old
  obtain ⟨P,full,once,links,_⟩ := extend (2*d+1) le_rfl
  exact ⟨P,full,once,links⟩

#print axioms recruit
end Erdos556External.C13BipartiteLongPath
