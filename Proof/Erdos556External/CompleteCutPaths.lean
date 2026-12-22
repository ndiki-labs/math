module
import all Erdos556External.NucleusWitnessCycle

/-! Private #556, Christian Hissibini.
Necessary prescribed real paths in the complete cut P,Q of orders m-1,m,
r85 IMPAIRS-NOYAUX-7M-4, opposite-colour nuclei branch.
The prescribed endpoints determine the parity. The number of vertices is
exactly m or m+1, and all vertices remain in the SAME supplied cut.
WIP, not admitted independently of its intended bridge consumer.
-/
namespace Erdos556External.CompleteCutPaths
open RamseyC9
set_option autoImplicit false

def InCut {N a b : Nat} (P : Fin a → Fin N) (Q : Fin b → Fin N) (v : Fin N) : Prop :=
  (∃ i,v=P i) ∨ (∃ j,v=Q j)

private theorem same_side {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u v : Fin a) (different : u≠v) :
    ∃ path : G.SimplePath (2*d) (P u) (P v),∀ i,InCut P Q (path.vertex i) := by
  let complete : Graph a := ⟨(· ≠ ·),Ne.symm,fun _ h => h rfl⟩
  obtain ⟨order,_⟩ := complete.clique_paths (length:=d) id (fun _ _ equal => equal)
    (fun _ _ different => different) u v different (by omega) (by omega)
  let outer := P ∘ order.vertex
  let inner := fun i : Fin d => Q ⟨i.val,by have := i.isLt;omega⟩
  have outerDistinct : Function.Injective outer := pDistinct.comp order.injective
  have innerDistinct : Function.Injective inner := by
    intro i j equal
    have values := congrArg (fun k : Fin b => k.val) (qDistinct equal)
    exact Fin.ext values
  let path := G.alternatingPath outer inner outerDistinct innerDistinct
    (fun i j => apart (order.vertex i) _)
    (fun i => cut (order.vertex i.castSucc) _)
    (fun i => G.symmetric (cut (order.vertex i.succ) _))
  have first : outer 0=P u := congrArg P order.first
  have last : outer (Fin.last d)=P v := congrArg P order.last
  refine ⟨⟨path.vertex,path.injective,path.first.trans first,path.last.trans last,path.consecutive⟩,?_⟩
  intro i
  change InCut P Q (if hi : i.val%2=0 then
    outer ⟨i.val/2,by omega⟩ else inner ⟨i.val/2,by omega⟩)
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

private theorem opposite_sides {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d+1≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u : Fin a) (v : Fin b) :
    ∃ path : G.SimplePath (2*d+1) (P u) (Q v),∀ i,InCut P Q (path.vertex i) := by
  obtain ⟨extra,_,extraFresh⟩ := choose_indices (s:=1) [u] (by simp;omega)
  let finish := extra 0
  have different : u≠finish := by
    have fresh : extra 0≠u := by simpa using extraFresh 0
    exact Ne.symm fresh
  obtain ⟨chosen,chosenDistinct,chosenFresh⟩ := choose_indices (s:=d) [v] (by simpa using roomQ)
  let inner := Q ∘ chosen
  obtain ⟨path,inside⟩ := same_side G positive roomP (show d≤d by omega)
    P inner pDistinct (qDistinct.comp chosenDistinct)
    (fun i j => apart i (chosen j)) (fun i j => cut i (chosen j)) u finish different
  have newEnd : ∀ i,path.vertex i≠Q v := by
    intro i equal
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact apart j v (atP.symm.trans equal)
    · exact chosenFresh j (by
        have indices := qDistinct (atQ.symm.trans equal)
        simpa only [List.mem_singleton] using indices)
  let full := path.snoc (Q v) newEnd (cut finish v)
  refine ⟨full,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inr ⟨v,full.last⟩
  | cast i =>
    have same : full.vertex i.castSucc=path.vertex i := by
      change Fin.lastCases (Q v) path.vertex i.castSucc=path.vertex i
      exact Fin.lastCases_castSucc i
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact Or.inl ⟨j,same.trans atP⟩
    · exact Or.inr ⟨chosen j,same.trans atQ⟩

theorem path_between_actual_cut_vertices {N m : Nat} (six : 6≤m) (G : Graph N)
    (P : Fin (m-1) → Fin N) (Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u v : Fin N) (uIn : InCut P Q u) (vIn : InCut P Q v) (different : u≠v) :
    ∃ (d : Nat) (path : G.SimplePath d u v),
      (d+1=m ∨ d+1=m+1) ∧ ∀ i,InCut P Q (path.vertex i) := by
  have sameLength : 2*(m/2)+1=m ∨ 2*(m/2)+1=m+1 := by omega
  have oppositeLength : 2*((m-1)/2)+1+1=m ∨ 2*((m-1)/2)+1+1=m+1 := by omega
  rcases uIn with ⟨i,atP⟩ | ⟨i,atQ⟩
  · rcases vIn with ⟨j,atP'⟩ | ⟨j,atQ⟩
    · subst u;subst v
      obtain ⟨path,inside⟩ := same_side G (show 1≤m/2 by omega)
        (show m/2+1≤m-1 by omega) (show m/2≤m by omega)
        P Q pDistinct qDistinct apart cut i j (fun same => different (congrArg P same))
      exact ⟨_,path,sameLength,inside⟩
    · subst u;subst v
      obtain ⟨path,inside⟩ := opposite_sides G (show 1≤(m-1)/2 by omega)
        (show (m-1)/2+1≤m-1 by omega) (show (m-1)/2+1≤m by omega)
        P Q pDistinct qDistinct apart cut i j
      exact ⟨_,path,oppositeLength,inside⟩
  · rcases vIn with ⟨j,atP⟩ | ⟨j,atQ'⟩
    · subst u;subst v
      obtain ⟨path,inside⟩ := opposite_sides G (show 1≤(m-1)/2 by omega)
        (show (m-1)/2+1≤m-1 by omega) (show (m-1)/2+1≤m by omega)
        P Q pDistinct qDistinct apart cut j i
      exact ⟨_,path.reverse,oppositeLength,fun k => inside k.rev⟩
    · subst u;subst v
      obtain ⟨path,inside⟩ := same_side G (show 1≤m/2 by omega)
        (show m/2+1≤m by omega) (show m/2≤m-1 by omega)
        Q P qDistinct pDistinct (fun i j => Ne.symm (apart j i))
        (fun i j => G.symmetric (cut j i)) i j (fun same => different (congrArg Q same))
      exact ⟨_,path,sameLength,fun k => (inside k).symm⟩

private theorem witness_selects_clique {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (A B : Fin m → Fin N)
    (aDistinct : Function.Injective A) (bDistinct : Function.Injective B)
    (apart : ∀ i j,A i≠B j) (cut : ∀ i j,colour (A i) (B j)=green)
    (w : Fin N) (outside : (∀ i,A i≠w) ∧ (∀ i,B i≠w))
    (palette : ∀ u,InCut A B u → colour w u=red ∨ colour w u=green)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour) :
    (∀ i,colour w (A i)=red) ∨ (∀ i,colour w (B i)=red) := by
  classical
  by_cases allA : ∀ i,colour w (A i)=red
  · exact Or.inl allA
  by_cases allB : ∀ i,colour w (B i)=red
  · exact Or.inr allB
  obtain ⟨i,badA⟩ := Classical.not_forall.mp allA
  obtain ⟨j,badB⟩ := Classical.not_forall.mp allB
  have first := (palette (A i) (Or.inl ⟨i,rfl⟩)).resolve_left badA
  have last := (palette (B j) (Or.inr ⟨j,rfl⟩)).resolve_left badB
  let G := colourGraph colour symmetric green
  obtain ⟨path,inside⟩ := opposite_sides G (show 1≤m-1 by omega)
    (show m-1+1≤m by omega) (show m-1+1≤m by omega)
    A B aDistinct bDistinct apart (fun i j => ⟨apart i j,cut i j⟩) i j
  have fresh : ∀ k,path.vertex k≠w := by
    intro k equal
    rcases inside k with ⟨h,atA⟩ | ⟨h,atB⟩
    · exact outside.1 h (atA.symm.trans equal)
    · exact outside.2 h (atB.symm.trans equal)
  let full := path.snoc w fresh
    ⟨outside.2 j,(symmetric (B j) w).trans last⟩
  have closed := G.cycle_embedding_of_closed_path full ⟨Ne.symm (outside.1 i),first⟩
  have cycle : Erdos556.MonochromaticCycle (2*(m-1)+1+1+1) colour :=
    ⟨full.vertex,full.injective,green,fun k => (closed k).2⟩
  have length : 2*(m-1)+1+1+1=2*m+1 := by omega
  rw [length] at cycle
  exact False.elim (cycleFree cycle)

private theorem split_filters {V : Type} (tag : V → Bool) (xs : List V) :
    (xs.filter tag).length+(xs.filter (fun x => !(tag x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases value : tag x <;> simp only [List.filter_cons,value] <;> simp_all <;> omega

theorem three_complete_witnesses_from_five {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (A B : Fin m → Fin N) (W : Fin 5 → Fin N)
    (aDistinct : Function.Injective A) (bDistinct : Function.Injective B)
    (apart : ∀ i j,A i≠B j) (cut : ∀ i j,colour (A i) (B j)=green)
    (outside : ∀ k,(∀ i,A i≠W k) ∧ (∀ i,B i≠W k))
    (palette : ∀ k u,InCut A B u → colour (W k) u=red ∨ colour (W k) u=green)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃ chosen : Fin 3 → Fin 5,Function.Injective chosen ∧
      ((∀ i j,colour (W (chosen i)) (A j)=red) ∨
       (∀ i j,colour (W (chosen i)) (B j)=red)) := by
  classical
  have choices (k) := witness_selects_clique two colour symmetric red green A B
    aDistinct bDistinct apart cut (W k) (outside k) (palette k) cycleFree
  let tag := fun k => decide (∀ j,colour (W k) (A j)=red)
  let first := (List.finRange 5).filter tag
  let second := (List.finRange 5).filter (fun k => !(tag k))
  have sizes : first.length+second.length=5 := by
    simpa only [first,second,List.length_finRange] using split_filters tag (List.finRange 5)
  have select (xs : List (Fin 5)) (distinct : xs.Nodup) (enough : 3≤xs.length) :
      ∃ chosen : Fin 3 → Fin 5,Function.Injective chosen ∧ ∀ i,chosen i∈xs := by
    let chosen := fun i : Fin 3 => xs[i.val]'(by have := i.isLt;omega)
    refine ⟨chosen,?_,fun i => List.getElem_mem _⟩
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq _ _ equal)
  by_cases roomA : 3≤first.length
  · obtain ⟨chosen,distinct,inside⟩ := select first ((List.nodup_finRange 5).filter _) roomA
    refine ⟨chosen,distinct,Or.inl ?_⟩
    intro i
    exact of_decide_eq_true (List.mem_filter.mp (inside i)).2
  · have roomB : 3≤second.length := by omega
    obtain ⟨chosen,distinct,inside⟩ := select second ((List.nodup_finRange 5).filter _) roomB
    refine ⟨chosen,distinct,Or.inr ?_⟩
    intro i
    have notA : ¬ (∀ j,colour (W (chosen i)) (A j)=red) := by
      intro allA
      have marked : tag (chosen i)=true := decide_eq_true allA
      have marker := (List.mem_filter.mp (inside i)).2
      simp [marked] at marker
    rcases choices (chosen i) with allA | allB
    · exact False.elim (notA allA)
    · exact allB

#check path_between_actual_cut_vertices
#print axioms path_between_actual_cut_vertices
#check three_complete_witnesses_from_five
#print axioms three_complete_witnesses_from_five
end Erdos556External.CompleteCutPaths
