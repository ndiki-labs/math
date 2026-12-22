module
import all C13SingleHoleShore
import all C13FourteenKernel
import all C13F0Transport
import all C13StabilityOnColourBlocks

/-! Christian Hissibini, private. Preserve the full cross paths in
the augmented side while keeping the two physical cliques available. -/
namespace Erdos556External.C13AugmentedKernel

open Erdos556 C13ParityChordTrace
open RamseyC9 (colourGraph)
open C13ParityChordTransport (edge_match)
open C13LongChordHole (isEdge)
set_option autoImplicit false

def graph (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x) (c : Fin 3) :
    SimpleGraph (Fin 49) :=
  C13StabilityOnColourBlocks.actual (colourGraph colour symm c)

structure Nucleus (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (outer inner : Fin 3) (base aux : Finset (Fin 49)) where
  cross : C13F0Transport.Kernel (graph colour symm outer)
  inFull : ∀ x∈cross.vertices,x∈base∪aux
  small : Finset (Fin 49)
  large : Finset (Fin 49)
  smallBase : small⊆base
  largeBase : large⊆base
  smallFull : ∀ x∈small,x∈Set.range cross.A
  largeFull : ∀ x∈large,x∈Set.range cross.B
  smallMin : 4≤small.card
  largeMin : 5≤large.card
  combined : 11≤small.card+large.card
  insideSmall : ∀ x∈small,∀ y∈small,x≠y→colour x y=inner
  insideLarge : ∀ x∈large,∀ y∈large,x≠y→colour x y=inner
  acrossClean : ∀ x∈small,∀ y∈large,colour x y=outer

private theorem chooseHole (colour : EdgeColouring 49) (_symm : ∀ x y,colour x y=colour y x)
    (a b c : Fin 3) (ac : a≠c) (bc : b≠c) {base aux : Finset (Fin 49)}
    (S : C13SingleHoleShore.Shore colour a b base aux) (P : Fin 14↪Fin 19) :
    ∃ h k : Fin 14, (h=k ∨ colour (S.vertex (P h)) (S.vertex (P k))=c) ∧
      ∀ i j,i≠j → colour (S.vertex (P i)) (S.vertex (P j))=c → edge i j=edge h k := by
  have missing (i j : Fin 14) (ne : i≠j)
      (h : colour (S.vertex (P i)) (S.vertex (P j))=c) : isEdge S.a S.b (P i) (P j) := by
    by_contra nonhole
    rcases S.palette _ _ (fun eq=>ne (P.injective eq)) nonhole with hA|hB
    · exact ac (hA.symm.trans h)
    exact bc (hB.symm.trans h)
  by_cases hasHole : ∃ h k : Fin 14,h≠k ∧ colour (S.vertex (P h)) (S.vertex (P k))=c
  · obtain ⟨h,k,distinct,blue⟩ := hasHole
    refine ⟨h,k,Or.inr blue,?_⟩
    intro i j ne new
    apply (edge_match i j h k).mpr
    rcases missing h k distinct blue with ⟨hh,hk⟩|⟨hh,hk⟩ <;>
      rcases missing i j ne new with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact Or.inl ⟨P.injective (hi.symm.trans hh), P.injective (hj.symm.trans hk)⟩
    · exact Or.inr ⟨P.injective (hj.symm.trans hk), P.injective (hi.symm.trans hh)⟩
    · exact Or.inr ⟨P.injective (hi.symm.trans hh), P.injective (hj.symm.trans hk)⟩
    exact Or.inl ⟨P.injective (hj.symm.trans hk), P.injective (hi.symm.trans hh)⟩
  exact ⟨0,0,Or.inl rfl,fun i j ne blue=>(hasHole ⟨i,j,ne,blue⟩).elim⟩

private theorem map_subset {α β : Type*} [DecidableEq β] (T : Finset α)
    (f : α↪β) (S : Finset β) (mem : ∀ i∈T,f i∈S) : T.map f⊆S := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact mem i hi

private theorem clip_counts {α : Type*} [DecidableEq α]
    (base aux A B : Finset α) (small : A.card=6) (large : B.card=7)
    (ab : Disjoint A B) (aIn : A⊆base∪aux) (bIn : B⊆base∪aux) (little : aux.card≤2) :
    4≤(A∩base).card ∧ 5≤(B∩base).card ∧ 11≤(A∩base).card+(B∩base).card := by
  have split (S : Finset α) : (S∩base).card+(S\base).card=S.card :=
    Finset.card_inter_add_card_sdiff S base
  have only (S : Finset α) (inS : S⊆base∪aux) : S\base⊆aux := by
    intro x hx
    obtain ⟨h,missing⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (inS h)).resolve_left missing
  have sep : Disjoint (A\base) (B\base) := Disjoint.mono
    Finset.sdiff_subset Finset.sdiff_subset ab
  have packed := Finset.card_le_card (Finset.union_subset (only A aIn) (only B bIn))
  rw [Finset.card_union_of_disjoint sep] at packed
  have tA := split A
  have tB := split B
  omega

theorem recruit (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (outer inner blue : Fin 3) (oi : outer≠inner) (ob : outer≠blue) (ib : inner≠blue)
    (no13 : ¬MonochromaticCycle 13 colour)
    {base aux : Finset (Fin 49)} (S : C13SingleHoleShore.Shore colour outer inner base aux)
    (smallAux : aux.card≤2)
    (clear : ∀ x∈base,∀ y∈base∪aux,¬(colourGraph colour symm blue).Adj x y)
    (P : Fin 14↪Fin 19) (rim : ∀ i,colour (S.vertex (P i)) (S.vertex (P (next i)))=outer) :
    Nonempty (Nucleus colour symm outer inner base aux) := by
  classical
  let R := P.trans S.vertex
  obtain ⟨h,k,hole,unique⟩ := chooseHole colour symm outer inner blue ob ib S P
  have palette (i j : Fin 14) (different : i≠j) (noBlue : colour (R i) (R j)≠blue) :
      colour (R i) (R j)=outer ∨ colour (R i) (R j)=inner := by
    rcases CliqueKernelClosure.colour_palette outer inner blue (colour (R i) (R j)) oi ob ib with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact (noBlue h).elim
  let paint (i j : Fin 14) : Option Bool := if i=j ∨ colour (R i) (R j)=blue then none
    else some (decide (colour (R i) (R j)=inner))
  have symmetric (i j : Fin 14) : paint i j=paint j i := by
    by_cases same : i=j
    · subst j
      rfl
    simp [paint,same,Ne.symm same,symm (R i) (R j)]
  have is_colour (i j : Fin 14) (c : Bool) (known : paint i j=some c) :
      colour (R i) (R j)=(if c then inner else outer) := by
    by_cases missing : i=j ∨ colour (R i) (R j)=blue
    · simp [paint,missing] at known
    have noBlue : colour (R i) (R j)≠blue := fun h=>missing (Or.inr h)
    have distinct : i≠j := fun h=>missing (Or.inl h)
    cases c
    · have notInner : colour (R i) (R j)≠inner := by simpa [paint,missing] using known
      exact (palette i j distinct noBlue).resolve_right notInner
    simpa [paint,missing] using known
  have hPaint : eval paint (edge h k)=none := by
    rw [actual_edge paint symmetric]
    change (if h=k ∨ colour (R h) (R k)=blue then none else _) = none
    exact ite_eq_left (show h=k ∨ colour (R h) (R k)=blue from hole)
  have other (e : Edge) (differentEdge : edge e.1 e.2≠edge h k) (different : e.1≠e.2) :
      ∃ c,eval paint e=some c := by
    have fresh : ¬(e.1=e.2 ∨ colour (R e.1) (R e.2)=blue) := by
      rintro (same|bad)
      · exact different same
      exact differentEdge (unique _ _ different bad)
    change ∃ c,(if e.1=e.2 ∨ colour (R e.1) (R e.2)=blue then none else _) = some c
    rw [ite_eq_right fresh]
    exact ⟨_,rfl⟩
  have onRim (i : Fin 14) : paint i (next i)=some false := by
    have input : colour (R i) (R (next i))=outer := rim i
    simp [paint,next_ne (by decide : 2≤14) i,input,ob,oi]
  obtain ⟨K⟩ := C13FourteenKernel.recruit paint symmetric h k hPaint other
    (fun w flag once links=>no13 ⟨R∘w,R.injective.comp once,if flag then inner else outer,
      fun i=>is_colour _ _ flag (links i)⟩) onRim
  let eA : Fin 6 ≃ ↥K.A := (finCongr (by rw [Fintype.card_coe,K.small])).trans (Fintype.equivFin _).symm
  let eB : Fin 7 ≃ ↥K.B := (finCongr (by rw [Fintype.card_coe,K.large])).trans (Fintype.equivFin _).symm
  let idxA : Fin 6 ↪ Fin 14 := ⟨fun i=>(eA i).val,Subtype.val_injective.comp eA.injective⟩
  let idxB : Fin 7 ↪ Fin 14 := ⟨fun i=>(eB i).val,Subtype.val_injective.comp eB.injective⟩
  have memA (i : Fin 6) : idxA i∈K.A := (eA i).property
  have memB (i : Fin 7) : idxB i∈K.B := (eB i).property
  have diff (i : Fin 6) (j : Fin 7) : idxA i≠idxB j := by
    intro eq
    exact Finset.disjoint_left.mp K.apart (memA i) (eq.symm ▸ memB j)
  have notR (i : Fin 6) (j : Fin 7) : R (idxA i)≠R (idxB j) :=
    fun eq=>diff i j (R.injective eq)
  let L := idxA.trans R
  let M := idxB.trans R
  let T := (Finset.univ : Finset (Fin 6 × Fin 7)).filter
    (fun ij=>¬(graph colour symm outer).Adj (L ij.1) (M ij.2))
  have miss (ij : Fin 6 × Fin 7) (hm : ij∈T) : edge (idxA ij.1) (idxB ij.2)=edge h k := by
    by_contra different
    exact (Finset.mem_filter.mp hm).2 ⟨notR ij.1 ij.2,is_colour _ _ false
      (K.across _ (memA ij.1) _ (memB ij.2) different)⟩
  have distinctHoles (x : Fin 6 × Fin 7) (hx : x∈T)
      (y : Fin 6 × Fin 7) (hy : y∈T) : x=y := by
    rcases (edge_match _ _ _ _).mp ((miss x hx).trans (miss y hy).symm) with ⟨xa,xb⟩|⟨xa,_⟩
    · exact Prod.ext (idxA.injective xa) (idxB.injective xb)
    exact (diff x.1 y.2 xa).elim
  have few : T.card≤3 := by
    by_contra over
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
    exact ne (distinctHoles x hx y hy)
  let Kcross : C13F0Transport.Kernel (graph colour symm outer) := ⟨L,M,notR,few⟩
  let A := K.A.map R
  let B := K.B.map R
  have aSub : A⊆base∪aux := map_subset K.A R _ (fun i _=>S.within (P i))
  have bSub : B⊆base∪aux := map_subset K.B R _ (fun i _=>S.within (P i))
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp K.apart hi (R.injective eq ▸ hj)
  obtain ⟨aLow,bLow,total⟩ := clip_counts base aux A B
    (by simpa only [A,Finset.card_map] using K.small)
    (by simpa only [B,Finset.card_map] using K.large) ab aSub bSub smallAux
  have retained (i j : Fin 14) (ne : i≠j) (left : R i∈base) : edge i j≠edge h k := by
    intro eq
    have distinct : R i≠R j := fun same=>ne (R.injective same)
    have blueEdge : colour (R i) (R j)=blue := by
      rcases (edge_match _ _ _ _).mp eq with ⟨hh,kk⟩|⟨hh,kk⟩
      · rw [hh,kk]
        exact hole.resolve_left (fun same=>ne (hh.trans (same.trans kk.symm)))
      rw [hh,kk]
      exact (symm (R k) (R h)).trans (hole.resolve_left (fun same=>ne (hh.trans (same.symm.trans kk.symm))))
    exact clear _ left _ (S.within (P j)) ⟨distinct,blueEdge⟩
  have innerOn (C : Finset (Fin 14))
      (col : ∀ i∈C,∀ j∈C,i≠j → edge i j≠edge h k → paint i j=some true) :
      ∀ x∈C.map R∩base,∀ y∈C.map R∩base,x≠y → colour x y=inner := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
    have different : i≠j := fun eq=>ne (congrArg R eq)
    exact is_colour _ _ true (col i hi j hj different (retained i j different (Finset.mem_inter.mp hx).2))
  refine ⟨⟨Kcross,?_,A∩base,B∩base,Finset.inter_subset_right,Finset.inter_subset_right,
    ?_,?_,aLow,bLow,total,innerOn K.A K.greenA,innerOn K.B K.greenB,?_⟩⟩
  · rintro x (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact S.within (P (idxA i))
    exact S.within (P (idxB j))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
    exact ⟨eA.symm ⟨i,hi⟩,congrArg (fun z : ↥K.A=>R z.val) (eA.apply_symm_apply ⟨i,hi⟩)⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
    exact ⟨eB.symm ⟨j,hj⟩,congrArg (fun z : ↥K.B=>R z.val) (eB.apply_symm_apply ⟨j,hj⟩)⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
  have ne : i≠j := fun eq=>Finset.disjoint_left.mp K.apart hi (eq.symm ▸ hj)
  exact is_colour _ _ false (K.across i hi j hj (retained i j ne (Finset.mem_inter.mp hx).2))

#print axioms recruit
end Erdos556External.C13AugmentedKernel
