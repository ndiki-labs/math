module
import all C13DenseRimFrom46
import all C12MaximalEarSeparator

/-! Christian Hissibini, private. Edge density in the actual terminal
bipartite graph forces a simple path with nine edges. -/
namespace Erdos556External.C13BipartiteNinePath

open RamseyC12
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem core {n : Nat} (G : Graph n) (S : List (Fin n))
    (distinct : S.Nodup) (dense : 4*S.length<G.edgeCountIn S) :
    ∃ T : List (Fin n),T.Nodup ∧ (∃ x,x∈T) ∧ ∀ x∈T,5≤G.degreeIn T x := by
  classical
  by_cases small : ∃ x∈S,G.degreeIn S x≤4
  · obtain ⟨x,hx,low⟩ := small
    have ledger := G.edgeCountIn_erase hx
    have length := List.length_erase_of_mem hx
    have positive : 0<S.length := by
      cases S with
      | nil => simp at hx
      | cons a rest => simp
    exact core G (S.erase x) (distinct.erase x) (by omega)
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

private theorem alternation {V : Type} (part : V→Bool) (first : V) (rest : List V)
    (alternates : (first::rest).IsChain (fun x y=>part x≠part y)) :
    ((first::rest).filter (fun x=>decide (part x≠part first))).length≤(first::rest).length/2 := by
  cases rest with
  | nil => simp
  | cons second tail =>
    cases tail with
    | nil =>
      rw [List.filter_cons,List.filter_cons]
      have h := (List.isChain_cons_cons.mp alternates).1.symm
      rw [ite_eq_right (by simp : ¬decide (part first≠part first)=true),ite_eq_left (decide_eq_true h)]
      simp
    | cons third suffix =>
      obtain ⟨hs,links⟩ := List.isChain_cons_cons.mp alternates
      obtain ⟨ht,next⟩ := List.isChain_cons_cons.mp links
      have firstThird : part third=part first := by
        cases hf : part first <;> cases hg : part second <;> cases hh : part third <;>
          simp_all
      have previous := alternation part third suffix next
      have opposite : part second≠part first := hs.symm
      have equal : ((first::second::third::suffix).filter (fun x=>decide (part x≠part first))).length=
          ((third::suffix).filter (fun x=>decide (part x≠part third))).length+1 := by
        rw [List.filter_cons,List.filter_cons]
        rw [ite_eq_right (by simp : ¬decide (part first≠part first)=true),
          ite_eq_left (decide_eq_true opposite),List.length_cons,firstThird]
      rw [equal]
      simp only [List.length_cons] at previous ⊢
      omega
termination_by rest.length

theorem recruit {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y) (dense : 4*n<G.edgeCount) :
    ∃ P : List (Fin n),P.length=10 ∧ P.Nodup ∧ P.IsChain (fun x y=>G.adj x y=true) := by
  classical
  obtain ⟨T,tDistinct,available,minimum⟩ := core G (List.finRange n) (List.nodup_finRange n)
    (by rw [List.length_finRange,Graph.edgeCountIn_finRange];exact dense)
  obtain ⟨first,firstAt⟩ := available
  have extend (k : Nat) (fit : k≤9) :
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
        have parity := alternation part a rest alternating
        change ((P.filter (fun x=>decide (part x≠part a))).length)≤P.length/2 at parity
        change P.length=k+1 at length
        let near := T.filter (fun b=>G.adj a b)
        have many : 5≤near.length := by
          change 5<=(T.filter (fun b=>G.adj a b)).length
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
  obtain ⟨P,full,once,links,_⟩ := extend 9 (by decide)
  exact ⟨P,full,once,links⟩

#print axioms recruit
end Erdos556External.C13BipartiteNinePath
