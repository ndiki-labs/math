module
import all Erdos556External.NucleusWitnessCycle

/-! Private #556, Christian Hissibini. Necessary nucleus-return structure:
two witnesses each with two red contacts in each actual m-clique close
an exact simple odd cycle. Thus at most one such witness survives.
Actual clique restriction preserves prescribed contacts. Candidate support,
not a separate progress unit or a recruited return by itself.
-/
namespace Erdos556External.NucleusBranchingWitnesses
open RamseyC9
set_option autoImplicit false

private theorem subclique_with_ends {N m : Nat} (three : 3≤m) (G : Graph N)
    (P : Fin m → Fin N) (distinct : Function.Injective P)
    (complete : ∀ i j,i≠j → G.Adj (P i) (P j))
    (p₀ p₁ : Fin m) (different : p₀≠p₁) :
    ∃ small : Fin (m-1) → Fin N,Function.Injective small ∧
      (∀ i,∃ j,small i=P j) ∧
      (∀ i j,i≠j → G.Adj (small i) (small j)) ∧
      small ⟨0,by omega⟩=P p₀ ∧ small ⟨m-2,by omega⟩=P p₁ := by
  obtain ⟨path,within⟩ := G.clique_paths (length:=m-2) P distinct complete p₀ p₁ different
    (by omega) (by omega)
  let label : Fin (m-1) → Fin (m-2+1) := fun i => ⟨i.val,by have := i.isLt;omega⟩
  have labelDistinct : Function.Injective label := by
    intro i j equal
    exact Fin.ext (congrArg (fun k : Fin (m-2+1) => k.val) equal)
  let small := path.vertex ∘ label
  have smallDistinct : Function.Injective small := path.injective.comp labelDistinct
  have inP : ∀ i,∃ j,small i=P j := fun i => within (label i)
  refine ⟨small,smallDistinct,inP,?_,?_,?_⟩
  · intro i j different
    obtain ⟨a,atA⟩ := inP i
    obtain ⟨b,atB⟩ := inP j
    have apart : a≠b := by
      intro equal
      exact different (smallDistinct (atA.trans ((congrArg P equal).trans atB.symm)))
    rw [atA,atB]
    exact complete a b apart
  · have index : label ⟨0,by omega⟩=0 := Fin.ext rfl
    change path.vertex (label ⟨0,by omega⟩)=P p₀
    rw [index]
    exact path.first
  · have index : label ⟨m-2,by omega⟩=Fin.last (m-2) := Fin.ext rfl
    change path.vertex (label ⟨m-2,by omega⟩)=P p₁
    rw [index]
    exact path.last

theorem cycle_from_two_branching_witnesses {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=red)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=red)
    (x y : Fin N) (different : x≠y)
    (awayP : ∀ i,P i≠x ∧ P i≠y) (awayQ : ∀ i,Q i≠x ∧ Q i≠y)
    (p₀ p₁ q₀ q₁ : Fin m) (pEnds : p₀≠p₁) (qEnds : q₀≠q₁)
    (xp : colour x (P p₀)=red) (yp : colour y (P p₁)=red)
    (xq : colour x (Q q₀)=red) (yq : colour y (Q q₁)=red) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  let G := colourGraph colour symmetric red
  obtain ⟨small,smallDistinct,within,complete,first,last⟩ := subclique_with_ends three G P pDistinct
    (fun i j different => ⟨fun equal => different (pDistinct equal),pClique i j different⟩) p₀ p₁ pEnds
  have smallApart : ∀ i j,small i≠Q j := by
    intro i j
    obtain ⟨k,atK⟩ := within i
    rw [atK]
    exact apart k j
  have smallAway : ∀ i,small i≠x ∧ small i≠y := by
    intro i
    obtain ⟨k,atK⟩ := within i
    rw [atK]
    exact awayP k
  have endDifferent : (⟨0,by omega⟩ : Fin (m-1))≠⟨m-2,by omega⟩ := by
    intro equal
    have values := congrArg (fun i : Fin (m-1) => i.val) equal
    change 0=m-2 at values
    omega
  exact NucleusWitnessCycle.cycle_from_real_cliques_and_two_witnesses three colour symmetric red small Q
    smallDistinct qDistinct smallApart (fun i j different => (complete i j different).2) qClique
    x y different smallAway awayQ ⟨0,by omega⟩ ⟨m-2,by omega⟩ q₀ q₁ endDifferent qEnds
    (by rw [first];exact xp) (by rw [last];exact yp) xq yq

def TwoContacts {N m : Nat} (colour : Erdos556.EdgeColouring N) (red : Fin 3)
    (P : Fin m → Fin N) (w : Fin N) : Prop :=
  ∃ i j : Fin m,i≠j ∧ colour w (P i)=red ∧ colour w (P j)=red

def DoubleBranching {N m : Nat} (colour : Erdos556.EdgeColouring N) (red : Fin 3)
    (P Q : Fin m → Fin N) (w : Fin N) : Prop :=
  TwoContacts colour red P w ∧ TwoContacts colour red Q w

private theorem contact_away {m : Nat} (good : Fin m → Prop)
    (two : ∃ i j : Fin m,i≠j ∧ good i ∧ good j) (excluded : Fin m) :
    ∃ i,i≠excluded ∧ good i := by
  obtain ⟨i,j,different,first,last⟩ := two
  by_cases same : i=excluded
  · exact ⟨j,fun equal => different (same.trans equal.symm),last⟩
  · exact ⟨i,same,first⟩

theorem at_most_one_double_branching {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=red)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=red)
    (Z : List (Fin N))
    (outside : ∀ w∈Z,∀ i,P i≠w ∧ Q i≠w)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∀ x∈Z,∀ y∈Z,DoubleBranching colour red P Q x → DoubleBranching colour red P Q y → x=y := by
  intro x xIn y yIn xBranches yBranches
  apply Classical.byContradiction
  intro different
  obtain ⟨p₀,_,_,xp,_⟩ := xBranches.1
  obtain ⟨q₀,_,_,xq,_⟩ := xBranches.2
  obtain ⟨p₁,pFresh,yp⟩ := contact_away (fun i => colour y (P i)=red) yBranches.1 p₀
  obtain ⟨q₁,qFresh,yq⟩ := contact_away (fun i => colour y (Q i)=red) yBranches.2 q₀
  exact cycleFree (cycle_from_two_branching_witnesses three colour symmetric red P Q pDistinct qDistinct
    apart pClique qClique x y different
    (fun i => ⟨(outside x xIn i).1,(outside y yIn i).1⟩)
    (fun i => ⟨(outside x xIn i).2,(outside y yIn i).2⟩)
    p₀ p₁ q₀ q₁ (Ne.symm pFresh) (Ne.symm qFresh) xp yp xq yq)

#check at_most_one_double_branching
end Erdos556External.NucleusBranchingWitnesses
