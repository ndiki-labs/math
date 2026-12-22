module
import all Erdos556External.BipartiteLeastReturn
import all Erdos556External.BipartitePackedChord

/-! Christian Hissibini. The true first attainable return and the
first possible backward terminal contact force a low opposite pair.
Under the degree-sum assumption, no backward terminal contact remains. -/
namespace Erdos556External.BipartiteNoBackwardEnd

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackingEnds
open BipartiteLeastReturn BipartitePackedHamiltonian BipartitePackedChord
open scoped Classical
set_option autoImplicit false
universe u

private theorem profile_sorted {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) :
    best.current.paths.Pairwise (fun P Q => Q.pairs≤P.pairs) := by
  have every (tail : List (PairedPath G side)) : ∀ pre,best.current.paths=pre++tail →
      tail.Pairwise (fun P Q => Q.pairs≤P.pairs) := by
    induction tail with
    | nil => intro pre eq;exact List.Pairwise.nil
    | cons P ps ih =>
      intro pre eq
      apply List.pairwise_cons.2
      constructor
      · intro Q appears
        obtain ⟨mid,end_,shape⟩ := List.append_of_mem appears
        apply ordered best pre mid end_ P Q
        simpa only [shape,List.append_assoc,List.cons_append] using eq
      · apply ih (pre++[P])
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq
  exact every best.current.paths [] rfl

private theorem size_by_index {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (pre₁ post₁ pre₂ post₂ : List (PairedPath G side))
    (P Q : PairedPath G side)
    (atP : best.current.paths=pre₁++P::post₁) (atQ : best.current.paths=pre₂++Q::post₂)
    (earlier : pre₁.length≤pre₂.length) : Q.pairs≤P.pairs := by
  have iLt : pre₁.length<best.current.paths.length := by
    rw [atP,List.length_append,List.length_cons]
    omega
  have jLt : pre₂.length<best.current.paths.length := by
    rw [atQ,List.length_append,List.length_cons]
    omega
  have value (pre post : List (PairedPath G side)) (R : PairedPath G side)
      (eq : best.current.paths=pre++R::post) (fits : pre.length<best.current.paths.length) :
      best.current.paths[pre.length]=R := by
    simp [eq,List.getElem_append_right]
  have first := value pre₁ post₁ P atP iLt
  have second := value pre₂ post₂ Q atQ jLt
  by_cases same : pre₁.length=pre₂.length
  · have atSame : (⟨pre₁.length,iLt⟩ : Fin best.current.paths.length)=⟨pre₂.length,jLt⟩ := Fin.ext same
    have values := congrArg (fun i : Fin best.current.paths.length => best.current.paths[i.val]) atSame
    have eq : P=Q := first.symm.trans (values.trans second)
    simp [eq]
  have sorted := List.pairwise_iff_getElem.1 (profile_sorted best)
    pre₁.length pre₂.length iLt jLt (by omega)
  simpa only [first,second] using sorted

private structure Backward {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (j : Nat) where
  before : List (PairedPath G side)
  after : List (PairedPath G side)
  here : PairedPath G side
  place : best.current.paths=before++here::after
  index : before.length=j
  earlier : PairedPath G side
  occurs : earlier∈before
  position : Fin earlier.pairs
  contacts : G.Adj (last here) (xSlot earlier position)

/-- The actual last vertex has no neighbour in an earlier block.
The proof compares the least possible backward contact with the
already chosen least return, keeping the original degree hypothesis. -/
theorem last_avoids_earlier {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y)
    {c : Nat} (high : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (L : Least G side)
    {v : V} (preV : v∈supports L.result.before) : ¬G.Adj (last L.result.here) v := by
  classical
  intro edge
  obtain ⟨T,earlier,inT⟩ := List.mem_flatMap.1 preV
  have vSide : side v=false := adjacent_part proper (last_part L.result.here) edge
  obtain ⟨r,rfl⟩ := slot_of_member T false inT vSide
  have seed : Nonempty (Backward L.best L.index) :=
    ⟨⟨L.result.before,L.result.later,L.result.here,L.result.place,L.result.atIndex,T,earlier,r,edge⟩⟩
  have yes : ∃ j,Nonempty (Backward L.best j) := ⟨L.index,seed⟩
  let j := Nat.find yes
  obtain ⟨B⟩ : Nonempty (Backward L.best j) := Nat.find_spec yes
  have jCap : j≤L.index := Nat.find_min' yes seed
  obtain ⟨pre,mid,whereR⟩ := List.append_of_mem B.occurs
  let R := B.earlier
  let afterR := mid++B.here::B.after
  have orderFull : L.best.current.paths=pre++R::mid++B.here::B.after := by
    simpa only [whereR,List.append_assoc,List.cons_append,R] using B.place
  have orderR : L.best.current.paths=pre++R::afterR := by
    simpa only [afterR,List.append_assoc,List.cons_append] using orderFull
  have earlierSize := congrArg List.length whereR
  simp only [List.length_append,List.length_cons,B.index] at earlierSize
  have preSmall : pre.length<j := by omega
  have degreeWithin (w : V) (neighbour : G.Adj (last R) w) : w∈R.support := by
    by_contra outside
    have part : side w=false := adjacent_part proper (last_part R) neighbour
    by_cases inPrefix : w∈supports pre
    · obtain ⟨Q,inPre,chosen⟩ := List.mem_flatMap.1 inPrefix
      obtain ⟨index,rfl⟩ := slot_of_member Q false chosen part
      exact Nat.find_min yes preSmall
        ⟨⟨pre,afterR,R,orderR,rfl,Q,inPre,index,neighbour⟩⟩
    by_cases inSuffix : w∈supports afterR
    · exact (not_later proper L.best pre afterR R orderR inSuffix).2 neighbour
    have fresh : w∉supports L.best.current.paths := by
      rw [orderR]
      simp only [supports,List.flatMap_append,List.flatMap_cons,List.mem_append,not_or]
      exact ⟨inPrefix,outside,inSuffix⟩
    let zero : Fin R.pairs := ⟨0,R.positive⟩
    let final : Fin R.pairs := ⟨R.pairs-1,by have := R.positive;omega⟩
    have endAt : ySlot R final=last R := by
      apply congrArg R.path.vertex
      apply Fin.ext
      change 2*(R.pairs-1)+1=2*R.pairs-1
      have := R.positive
      omega
    have path : Forward w (R::afterR) (first R) :=
      Forward.stop R afterR zero final (Nat.zero_le _) (endAt.symm ▸ neighbour)
    have rests : w∈leftover L.best.current false := (leftover_iff L.best.current false w).2 ⟨part,fresh⟩
    exact L.least L.best L.front pre.length (preSmall.trans_le jCap)
      ⟨⟨pre,R,afterR,orderR,rfl,w,rests,path⟩⟩
  let A := contactSlots R (last R) false
  have indexLower (i : ↥A) : B.here.pairs ≤ i.val.val := by
    by_contra! early
    exact no_early_closing_chord L.best pre mid B.after R B.here orderFull B.position
      B.contacts i.val early ((mem_contactSlots R (last R) false i.val).1 i.property)
  let f (i : ↥A) : Fin (R.pairs-B.here.pairs) :=
    ⟨i.val.val-B.here.pairs,by have := i.val.isLt;have := indexLower i;omega⟩
  have once : Function.Injective f := by
    intro a b equal
    have value := congrArg Fin.val equal
    have ap := indexLower a
    have bp := indexLower b
    change a.val.val-B.here.pairs=b.val.val-B.here.pairs at value
    exact Subtype.ext (Fin.ext (by omega))
  have count := Fintype.card_le_of_injective f once
  rw [Fintype.card_coe,Fintype.card_fin] at count
  have exactR : A.card=G.degree (last R) := degree_inside proper R (last_part R) degreeWithin
  rw [exactR] at count
  have exactFirst := degree_inside proper L.result.here (b := true) (first_part L.result.here)
    (fun _ edge => first_within proper L edge)
  have cap := Finset.card_le_univ (contactSlots L.result.here (first L.result.here) true)
  rw [exactFirst,Fintype.card_fin] at cap
  have width := size_by_index L.best B.before B.after L.result.before L.result.later
    B.here L.result.here B.place L.result.place (by rw [B.index,L.result.atIndex];exact jCap)
  have constraints := ordered L.best pre mid B.after R B.here orderFull
  have fewer := short R
  have excessive := high (first L.result.here) (last R) (first_part L.result.here) (last_part R)
  omega

#check last_avoids_earlier
#print axioms last_avoids_earlier

end Erdos556External.BipartiteNoBackwardEnd
