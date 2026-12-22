module
import all C13BrandtBipartiteDeletion
import all C13DenseColour
import all C12RimSplice

/-! Christian Hissibini, private. Assemble the exact C13 specialization
of Brandt's descent. The hamiltonian case and the degree bound outside
a longest cycle are named inputs. The bipartite deletion branch is
proved from its actual graph and edge budget. -/
namespace Erdos556External.C13BrandtDescent

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
set_option autoImplicit false
set_option maxRecDepth 16384

def HamiltonianInput : Prop :=
  ∀ {s : Nat} (G : Graph s),13≤s → s≤49 →
    ¬(relation G).Bipartite → (s-1)*(s-1)+4<4*G.edgeCount →
    G.ContainsCycle s → G.ContainsCycle 13

def OutsideDegreeInput : Prop :=
  ∀ {s k : Nat} (G : Graph s) (C : Rim G k),13≤k → k<s → s≤49 →
    (∀ l,k<l→¬G.ContainsCycle l) →
    ∃ u : Fin s,u∉Set.range C.vertices ∧ 2*G.degreeIn (List.finRange s) u≤s-1

private theorem remove_edge_count {s : Nat} (G : Graph s) (u : Fin s)
    (E : Fin (s-1) ↪ Fin s) (range : ∀ x,x∈Set.range E↔x≠u) :
    G.edgeCount=(G.induced E E.injective).edgeCount+G.degreeIn (List.finRange s) u := by
  classical
  let R := (List.finRange (s-1)).map E
  have uniq : R.Nodup := (List.nodup_finRange _).map E.injective
  have mem (x : Fin s) : x∈R ↔ x≠u := by
    rw [←range x]
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have lists : ([u]++R).Perm (List.finRange s) := by
    apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange _)).mpr
    · intro x
      simp only [List.mem_append,List.mem_singleton,List.mem_finRange,iff_true]
      exact (eq_or_ne x u).imp_right (mem x).mpr
    · exact List.nodup_append.mpr ⟨by simp,uniq,by
        intro x hx y hy eq
        obtain rfl := List.mem_singleton.mp hx
        exact (mem y).mp hy eq.symm⟩
  have whole := (G.edgeCountIn_perm lists).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append] at whole
  have interior := G.edgeCountIn_induced E E.injective (List.finRange (s-1))
  rw [Graph.edgeCountIn_finRange] at interior
  change (G.induced E E.injective).edgeCount=G.edgeCountIn R at interior
  have one : G.edgeCountIn [u]=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
  have across : G.cutCount [u] R=G.degreeIn R u := by rfl
  have degree : G.degreeIn (List.finRange s) u=G.degreeIn R u := by
    unfold Graph.degreeIn
    rw [←lists.countP_eq]
    simp [G.loopless]
  rw [one,Nat.zero_add,across,←interior,←degree] at whole
  exact whole

private theorem step_density (n e removed rest : Nat) (positive : 1≤n)
    (dense : n*n+4<4*e) (small : 2*removed≤n) (account : e=rest+removed) :
    (n-1)*(n-1)+4<4*rest := by
  have equiv : n*n+1=(n-1)*(n-1)+2*n := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le positive
    simp only [Nat.add_sub_cancel_left]
    ring
  by_cases even : n%2=0
  · have divisible : n*n%4=0 := by
      rw [Nat.mul_mod]
      have choice : n%4=0 ∨ n%4=2 := by omega
      rcases choice with h|h <;> rw [h]
    omega
  omega

private theorem exclude_aux (hamiltonian : HamiltonianInput) (outside : OutsideDegreeInput)
    (s : Nat) (large : 13≤s) (small : s≤49) (G : Graph s) (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)+4<4*G.edgeCount)
    (available : ∃ k,13≤k ∧ G.ContainsCycle k) : G.ContainsCycle 13 := by
  classical
  let bound (k : Nat) := 13≤k ∧ G.ContainsCycle k
  have cycle_size {k : Nat} (has : G.ContainsCycle k) : k≤s := by
    obtain ⟨f,once,_⟩ := has
    simpa using Fintype.card_le_of_injective f once
  let k := Nat.findGreatest bound s
  obtain ⟨a,low,existsCycle⟩ := available
  have good : bound k := Nat.findGreatest_spec (cycle_size existsCycle) (show bound a from ⟨low,existsCycle⟩)
  obtain ⟨long,⟨f,once,edges⟩⟩ := good
  let R : Rim G k := ⟨⟨f,once⟩,edges⟩
  have maximal (l : Nat) (bigger : k<l) (has : G.ContainsCycle l) : False :=
    (Nat.not_le_of_lt bigger) (Nat.le_findGreatest (cycle_size has) (show bound l from ⟨by omega,has⟩))
  have fits : k≤s := cycle_size (C12RimSplice.exactRim G R)
  by_cases full : k=s
  · have witness := C12RimSplice.exactRim G R
    rw [full] at witness
    exact hamiltonian G large small odd dense witness
  obtain ⟨u,off,du⟩ := outside G R long (by omega) small maximal
  let keep := (Finset.univ : Finset (Fin s)).erase u
  have cardinal : Fintype.card (↥(keep : Set (Fin s)))=s-1 := by
    exact (Fintype.card_coe keep).trans (by
      dsimp [keep]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin])
  let label := (finCongr cardinal.symm).trans (Fintype.equivFin (↥(keep : Set (Fin s)))).symm
  let E : Fin (s-1) ↪ Fin s := label.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have range (x : Fin s) : x∈Set.range E↔x≠u := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_erase.mp (label i).property).1
    intro h
    have inside : x∈keep := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    exact ⟨label.symm ⟨x,inside⟩,congrArg Subtype.val (label.apply_symm_apply ⟨x,inside⟩)⟩
  let H := G.induced E E.injective
  have remDense : (s-1-1)*(s-1-1)+4<4*H.edgeCount :=
    step_density (s-1) G.edgeCount (G.degreeIn (List.finRange s) u) H.edgeCount (by omega)
      dense du (remove_edge_count G u E range)
  have originalDense : (s-1)*(s-1)/4+1<G.edgeCount := by omega
  have outsideR (i : Fin k) : R.vertices i≠u := fun same=>off ⟨i,same⟩
  by_cases bip : (relation H).Bipartite
  · obtain ⟨part,proper⟩ := bip
    obtain ⟨l,bigger,ht⟩ := C13BrandtBipartiteDeletion.longer G E u range odd originalDense
      part proper remDense R outsideR
    exact (maximal l bigger ht).elim
  have remAvail : ∃ l,13≤l ∧ H.ContainsCycle l := by
    have labels (i : Fin k) : R.vertices i∈Set.range E := (range _).mpr (outsideR i)
    let v (i : Fin k) := Classical.choose (labels i)
    have same (i : Fin k) : E (v i)=R.vertices i := Classical.choose_spec (labels i)
    refine ⟨k,long,⟨v,?_,?_⟩⟩
    · intro i j hit
      exact R.vertices.injective ((same i).symm.trans ((congrArg E hit).trans (same j)))
    intro i j next
    change G.adj (E (v i)) (E (v j))=true
    rw [same i,same j]
    exact R.follows _ _ next
  have smaller := exclude_aux hamiltonian outside (s-1) (by omega) (by omega) H bip remDense remAvail
  obtain ⟨put,distinct,links⟩ := smaller
  exact ⟨E ∘ put,E.injective.comp distinct,links⟩
termination_by s
decreasing_by omega

theorem exact (hamiltonian : HamiltonianInput) (outside : OutsideDegreeInput)
    {s : Nat} (G : Graph s) (large : 13≤s) (small : s≤49) (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)+4<4*G.edgeCount)
    (available : ∃ k,13≤k ∧ G.ContainsCycle k) : G.ContainsCycle 13 :=
  exclude_aux hamiltonian outside s large small G odd dense available

#print axioms exact
end Erdos556External.C13BrandtDescent
