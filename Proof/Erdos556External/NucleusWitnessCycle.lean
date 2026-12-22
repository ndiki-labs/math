module
import all Erdos556External.ExteriorBlockReduction
import all RamseyC9.Stable15
import all RamseyC9.LongCycleSaturation

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-NOYAUX-7M-4, final green-clique branch:
two actual exterior witnesses with distinct contacts in each of two
disjoint cliques of orders m-1,m construct an actual odd cycle.
This consumes supplied cliques and contacts; it does not recruit them.
WIP, excluded from the admitted inventory pending its independent replay.
-/
namespace Erdos556External.NucleusWitnessCycle
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem snoc_members {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (v : Fin N) (fresh : ∀ i,P.vertex i≠v)
    (edge : G.Adj b v) (i : Fin (d+2)) :
    (P.snoc v fresh edge).vertex i=v ∨
      ∃ j,(P.snoc v fresh edge).vertex i=P.vertex j := by
  induction i using Fin.lastCases with
  | last => exact Or.inl (P.snoc v fresh edge).last
  | cast i =>
    apply Or.inr
    refine ⟨i,?_⟩
    change Fin.lastCases v P.vertex i.castSucc=P.vertex i
    exact Fin.lastCases_castSucc i

private theorem through_clique {N a : Nat} (G : Graph N) (two : 2≤a)
    (clique : Fin a → Fin N) (injective : Function.Injective clique)
    (complete : ∀ i j,i≠j → G.Adj (clique i) (clique j))
    (x y : Fin N) (different : x≠y)
    (outside : ∀ i,clique i≠x ∧ clique i≠y)
    (p q : Fin a) (ends : p≠q)
    (first : G.Adj x (clique p)) (last : G.Adj y (clique q)) :
    ∃ path : G.SimplePath (a-1+2) y x,
      ∀ i,path.vertex i=x ∨ path.vertex i=y ∨ ∃ j,path.vertex i=clique j := by
  obtain ⟨P,within⟩ := G.clique_paths clique injective complete p q ends
    (show 0<a-1 by omega) (show a-1<a by omega)
  have freshY : ∀ i,P.vertex i≠y := by
    intro i same
    obtain ⟨j,location⟩ := within i
    exact (outside j).2 (location.symm.trans same)
  let Q := P.snoc y freshY (G.symmetric last)
  have inQ (i) : Q.vertex i=y ∨ ∃ j,Q.vertex i=clique j := by
    rcases snoc_members P y freshY (G.symmetric last) i with location | ⟨j,location⟩
    · exact Or.inl location
    · obtain ⟨k,inside⟩ := within j
      exact Or.inr ⟨k,location.trans inside⟩
  have freshX : ∀ i,Q.reverse.vertex i≠x := by
    intro i same
    change Q.vertex i.rev=x at same
    rcases inQ i.rev with location | ⟨j,location⟩
    · exact different (same.symm.trans location)
    · exact (outside j).1 (location.symm.trans same)
  let T := Q.reverse.snoc x freshX (G.symmetric first)
  refine ⟨T,?_⟩
  intro i
  rcases snoc_members Q.reverse x freshX (G.symmetric first) i with location | ⟨j,location⟩
  · exact Or.inl location
  · rcases inQ j.rev with endY | ⟨k,inside⟩
    · exact Or.inr (Or.inl (location.trans endY))
    · exact Or.inr (Or.inr ⟨k,location.trans inside⟩)

private theorem cycle_from_two_cliques {N a b : Nat} (G : Graph N)
    (twoA : 2≤a) (twoB : 2≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → G.Adj (P i) (P j))
    (qClique : ∀ i j,i≠j → G.Adj (Q i) (Q j))
    (x y : Fin N) (different : x≠y)
    (awayP : ∀ i,P i≠x ∧ P i≠y) (awayQ : ∀ i,Q i≠x ∧ Q i≠y)
    (p₀ p₁ : Fin a) (q₀ q₁ : Fin b) (pEnds : p₀≠p₁) (qEnds : q₀≠q₁)
    (xp : G.Adj x (P p₀)) (yp : G.Adj y (P p₁))
    (xq : G.Adj x (Q q₀)) (yq : G.Adj y (Q q₁)) :
    ContainsExact G (a+b+2) := by
  obtain ⟨left,leftWithin⟩ := through_clique G twoA P pDistinct pClique
    x y different awayP p₀ p₁ pEnds xp yp
  obtain ⟨right,rightWithin⟩ := through_clique G twoB Q qDistinct qClique
    y x (Ne.symm different) (fun i => ⟨(awayQ i).2,(awayQ i).1⟩)
    q₁ q₀ (Ne.symm qEnds) yq xq
  have leftNotX (i : Fin (a-1+2+1)) (before : i.val<a-1+2) : left.vertex i≠x := by
    intro same
    have bad := congrArg Fin.val (left.injective (same.trans left.last.symm))
    change i.val=a-1+2 at bad
    omega
  have rightNotY (i : Fin (b-1+2+1)) (before : i.val<b-1+2) : right.vertex i≠y := by
    intro same
    have bad := congrArg Fin.val (right.injective (same.trans right.last.symm))
    change i.val=b-1+2 at bad
    omega
  have separate : ∀ i j,i.val<a-1+2 → j.val<b-1+2 → left.vertex i≠right.vertex j := by
    intro i j beforeI beforeJ same
    rcases leftWithin i with atX | atY | ⟨p,atP⟩
    · exact leftNotX i beforeI atX
    · exact rightNotY j beforeJ (same.symm.trans atY)
    · rcases rightWithin j with atY | atX | ⟨q,atQ⟩
      · exact (awayP p).2 (atP.symm.trans (same.trans atY))
      · exact (awayP p).1 (atP.symm.trans (same.trans atX))
      · exact apart p q (atP.symm.trans (same.trans atQ))
  have cycle := G.cycle_of_two_paths left right (by omega) (by omega) separate
  have length : (a-1+2)+(b-1+2)=a+b+2 := by omega
  rw [length] at cycle
  exact cycle

theorem cycle_from_real_cliques_and_two_witnesses {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (P : Fin (m-1) → Fin N) (Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=c)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=c)
    (x y : Fin N) (different : x≠y)
    (awayP : ∀ i,P i≠x ∧ P i≠y) (awayQ : ∀ i,Q i≠x ∧ Q i≠y)
    (p₀ p₁ : Fin (m-1)) (q₀ q₁ : Fin m)
    (pEnds : p₀≠p₁) (qEnds : q₀≠q₁)
    (xp : colour x (P p₀)=c) (yp : colour y (P p₁)=c)
    (xq : colour x (Q q₀)=c) (yq : colour y (Q q₁)=c) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  let G := colourGraph colour symmetric c
  have actual := cycle_from_two_cliques G (show 2≤m-1 by omega) (show 2≤m by omega)
    P Q pDistinct qDistinct apart
    (fun i j different => ⟨fun same => different (pDistinct same),pClique i j different⟩)
    (fun i j different => ⟨fun same => different (qDistinct same),qClique i j different⟩)
    x y different awayP awayQ p₀ p₁ q₀ q₁ pEnds qEnds
    ⟨Ne.symm (awayP p₀).1,xp⟩ ⟨Ne.symm (awayP p₁).2,yp⟩
    ⟨Ne.symm (awayQ q₀).1,xq⟩ ⟨Ne.symm (awayQ q₁).2,yq⟩
  have length : (m-1)+m+2=2*m+1 := by omega
  rw [length] at actual
  obtain ⟨vertices,distinct,edges⟩ := actual
  exact ⟨vertices,distinct,c,fun i => (edges i).2⟩

private theorem good_contact_away {a : Nat} (three : 3≤a)
    (good : Fin a → Prop)
    (oneBad : ∀ i j,¬good i → ¬good j → i=j) (excluded : Fin a) :
    ∃ i,i≠excluded ∧ good i := by
  classical
  obtain ⟨pick,distinct,fresh⟩ := choose_indices (s:=2) [excluded] (by simpa using three)
  have zeroFresh : pick 0≠excluded := by simpa using fresh 0
  have oneFresh : pick 1≠excluded := by simpa using fresh 1
  by_cases firstGood : good (pick 0)
  · exact ⟨pick 0,zeroFresh,firstGood⟩
  · have secondGood : good (pick 1) := by
      apply Classical.byContradiction
      intro bad
      have impossible := congrArg Fin.val (distinct (oneBad _ _ firstGood bad))
      change 0=1 at impossible
      omega
    exact ⟨pick 1,oneFresh,secondGood⟩

theorem cycle_from_real_cliques_and_almost_complete_witnesses {N m : Nat} (four : 4≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (P : Fin (m-1) → Fin N) (Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=c)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=c)
    (x y : Fin N) (different : x≠y)
    (awayP : ∀ i,P i≠x ∧ P i≠y) (awayQ : ∀ i,Q i≠x ∧ Q i≠y)
    (fewExceptions : ∀ w,w=x ∨ w=y → ∀ u v,
      ((∃ i,u=P i) ∨ (∃ j,u=Q j)) →
      ((∃ i,v=P i) ∨ (∃ j,v=Q j)) →
      colour w u≠c → colour w v≠c → u=v) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  have fewP (w) (inWitnesses : w=x ∨ w=y) :
      ∀ i j,colour w (P i)≠c → colour w (P j)≠c → i=j := by
    intro i j badI badJ
    exact pDistinct (fewExceptions w inWitnesses _ _
      (Or.inl ⟨i,rfl⟩) (Or.inl ⟨j,rfl⟩) badI badJ)
  have fewQ (w) (inWitnesses : w=x ∨ w=y) :
      ∀ i j,colour w (Q i)≠c → colour w (Q j)≠c → i=j := by
    intro i j badI badJ
    exact qDistinct (fewExceptions w inWitnesses _ _
      (Or.inr ⟨i,rfl⟩) (Or.inr ⟨j,rfl⟩) badI badJ)
  obtain ⟨p₀,_,xp⟩ := good_contact_away (show 3≤m-1 by omega)
    (fun i => colour x (P i)=c) (fewP x (Or.inl rfl)) ⟨0,by omega⟩
  obtain ⟨p₁,neqP,yp⟩ := good_contact_away (show 3≤m-1 by omega)
    (fun i => colour y (P i)=c) (fewP y (Or.inr rfl)) p₀
  obtain ⟨q₀,_,xq⟩ := good_contact_away (show 3≤m by omega)
    (fun i => colour x (Q i)=c) (fewQ x (Or.inl rfl)) ⟨0,by omega⟩
  obtain ⟨q₁,neqQ,yq⟩ := good_contact_away (show 3≤m by omega)
    (fun i => colour y (Q i)=c) (fewQ y (Or.inr rfl)) q₀
  exact cycle_from_real_cliques_and_two_witnesses (by omega) colour symmetric c P Q
    pDistinct qDistinct apart pClique qClique x y different awayP awayQ
    p₀ p₁ q₀ q₁ (Ne.symm neqP) (Ne.symm neqQ) xp yp xq yq

#check cycle_from_real_cliques_and_two_witnesses
#print axioms cycle_from_real_cliques_and_two_witnesses
#check cycle_from_real_cliques_and_almost_complete_witnesses
#print axioms cycle_from_real_cliques_and_almost_complete_witnesses
end Erdos556External.NucleusWitnessCycle
