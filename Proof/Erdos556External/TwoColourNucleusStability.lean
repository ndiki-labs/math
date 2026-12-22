module
import all Erdos556External.CliqueBridgePaths
import all Erdos556External.NucleusRecruitment
import all Erdos556External.ConsecutiveCycleUpper
import all Erdos556External.PathCyclePrimitives
import all Erdos556External.CutStarCleaning
import all Erdos556.OddReturn
import Mathlib.Data.List.FinRange

/-! Private #556, Christian Hissibini. Necessary used-domain proof of
the odd two-colour stability step (Nikiforov-Schelp Theorem2, section4.1,
arXiv math/0602627v2). The published statement is not assumed. The own
consecutive-cycle upper gives the actual nucleus; its extension and the
single-vertex cleaning must retain the whole listed vertex domain.
Only necessary consumers are to be selected; helpers are not progress units.
-/
namespace Erdos556External.TwoColourNucleusStability
open Erdos556 Erdos556Splices
set_option autoImplicit false

theorem no_matching_across_extensions {N m : Nat} (three : 3≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (left right coreLeft coreRight : List (Fin N))
    (leftCoreDistinct : coreLeft.Nodup) (rightCoreDistinct : coreRight.Nodup)
    (leftInside : coreLeft⊆left) (rightInside : coreRight⊆right)
    (leftStock : m≤coreLeft.length) (rightStock : m+1≤coreRight.length)
    (apart : ∀ x∈left,∀ y∈right,x≠y)
    (leftClique : ∀ x∈coreLeft,∀ y∈coreLeft,x≠y → colour x y=c)
    (rightClique : ∀ x∈coreRight,∀ y∈coreRight,x≠y → colour x y=c)
    (leftAttach : ∀ x∈left,∀ z∈coreLeft,x≠z → colour x z=c)
    (rightAttach : ∀ x∈right,∀ z∈coreRight,x≠z → colour x z=c)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ u∈left,∀ v∈right,∀ x∈left,∀ y∈right,
      colour u v=c → colour x y=c → u=x ∨ v=y := by
  intro u hu v hv x hx y hy first second
  by_cases sameLeft : u=x
  · exact Or.inl sameLeft
  by_cases sameRight : v=y
  · exact Or.inr sameRight
  apply False.elim
  obtain ⟨p,pFirst,pLast,pSupport⟩ := CliqueBridgePaths.between_ends (n:=m) colour symmetric c coreLeft
    leftCoreDistinct three leftStock leftClique u x sameLeft (leftAttach u hu) (leftAttach x hx)
  obtain ⟨q,qFirst,qLast,qSupport⟩ := CliqueBridgePaths.between_ends (n:=m+1) colour symmetric c coreRight
    rightCoreDistinct (by omega) rightStock rightClique y v (Ne.symm sameRight) (rightAttach y hy) (rightAttach v hv)
  have pIn : ∀ i,p.vertex i∈left := by
    intro i
    rcases pSupport i with equal|equal|member
    · exact equal ▸ hu
    · exact equal ▸ hx
    · exact leftInside member
  have qIn : ∀ i,q.vertex i∈right := by
    intro i
    rcases qSupport i with equal|equal|member
    · exact equal ▸ hy
    · exact equal ▸ hv
    · exact rightInside member
  have exit : colour (p.vertex ⟨m-1,by omega⟩) (q.vertex ⟨0,by omega⟩)=c := by
    rw [pLast,qFirst]
    exact second
  have back : colour (q.vertex ⟨(m+1)-1,by omega⟩) (p.vertex ⟨0,by omega⟩)=c := by
    rw [qLast,pFirst]
    exact (symmetric _ _).trans first
  have cycle := OddReturn.closePaths colour c (by omega) (by omega) p q
    (fun i j => apart _ (pIn i) _ (qIn j)) exit back
  have length : m+(m+1)=2*m+1 := by omega
  exact cycleFree (by simpa only [length] using cycle)

#print axioms Erdos556External.TwoColourNucleusStability.no_matching_across_extensions

theorem extend_actual_nucleus {N m : Nat} (three : 3≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c d : Fin 3) (different : c≠d)
    (host : List (Fin N)) (distinct : host.Nodup)
    (P : Fin m → Fin N) (Q : Fin (m+1) → Fin N)
    (pi : Function.Injective P) (qi : Function.Injective Q)
    (pIn : ∀ i,P i∈host) (qIn : ∀ i,Q i∈host) (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=c)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=c)
    (cut : ∀ i j,colour (P i) (Q j)=d)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ left right : List (Fin N),(left++right).Nodup ∧
      (∀ x,x∈host ↔ x∈left++right) ∧ host.length=left.length+right.length ∧
      (∀ i,P i∈left) ∧ (∀ i,Q i∈right) ∧
      (∀ x∈left,∀ i,x≠P i → colour x (P i)=c) ∧
      (∀ x∈right,∀ i,x≠Q i → colour x (Q i)=c) ∧
      ∀ u∈left,∀ v∈right,∀ x∈left,∀ y∈right,
        colour u v=c → colour x y=c → u=x ∨ v=y := by
  classical
  let left := host.filter (fun x => decide (∀ i,x≠P i → colour x (P i)=c))
  let right := DistinctRepresentatives.available host left
  have leftData : ∀ x,x∈left ↔ x∈host ∧ ∀ i,x≠P i → colour x (P i)=c := by
    intro x;simp [left]
  have rightData : ∀ x,x∈right ↔ x∈host ∧ x∉left := fun x => DistinctRepresentatives.mem_available x host left
  have pLeft : ∀ i,P i∈left := by
    intro i
    apply (leftData (P i)).mpr
    refine ⟨pIn i,?_⟩
    intro j ne
    exact pClique i j (fun equal => ne (congrArg P equal))
  have qRight : ∀ j,Q j∈right := by
    intro j
    apply (rightData (Q j)).mpr
    refine ⟨qIn j,?_⟩
    intro member
    let i : Fin m := ⟨0,by omega⟩
    have red := ((leftData (Q j)).mp member).2 i (Ne.symm (apart i j))
    have blue : colour (Q j) (P i)=d := (symmetric _ _).trans (cut i j)
    exact different (red.symm.trans blue)
  have leftAttach : ∀ x∈left,∀ i,x≠P i → colour x (P i)=c := fun x hx => ((leftData x).mp hx).2
  have rightAttach : ∀ x∈right,∀ j,x≠Q j → colour x (Q j)=c := by
    intro x hx j ne
    obtain ⟨xIn,notLeft⟩ := (rightData x).mp hx
    by_cases inQ : ∃ k,x=Q k
    · obtain ⟨k,equal⟩ := inQ
      rw [equal]
      exact qClique k j (fun same => ne (equal.trans (congrArg Q same)))
    · have awayP : ∀ i,P i≠x := by
        intro i equal
        exact notLeft (equal ▸ pLeft i)
      have awayQ : ∀ i,Q i≠x := fun i equal => inQ ⟨i,equal.symm⟩
      have blueP : ∃ i,colour x (P i)=d := by
        apply Classical.byContradiction
        intro absent
        apply notLeft
        apply (leftData x).mpr
        refine ⟨xIn,?_⟩
        intro i ne
        exact (palette x xIn (P i) (pIn i) ne).resolve_right (fun edge => absent ⟨i,edge⟩)
      obtain ⟨i,first⟩ := blueP
      rcases palette x xIn (Q j) (qIn j) ne with good|bad
      · exact good
      · exfalso
        let G := RamseyC9.colourGraph colour symmetric d
        obtain ⟨vertices,injective,rim⟩ := PathCyclePrimitives.opposite_attachment_cycle (by omega) G P Q pi qi apart
          (fun i j => ⟨apart i j,cut i j⟩) (Nat.le_refl m) (by omega) x awayP awayQ i j
          ⟨Ne.symm (awayP i),first⟩ ⟨awayQ j,(symmetric _ _).trans bad⟩
        exact cycleFree ⟨vertices,injective,d,fun k => (rim k).2⟩
  have leftND : left.Nodup := distinct.filter _
  have rightND : right.Nodup := distinct.filter _
  have sidesApart : ∀ x∈left,∀ y∈right,x≠y := by
    intro x hx y hy equal
    exact ((rightData y).mp hy).2 (equal ▸ hx)
  have joinedND : (left++right).Nodup := List.nodup_append.mpr ⟨leftND,rightND,sidesApart⟩
  have covers : ∀ x,x∈host ↔ x∈left++right := by
    intro x
    constructor
    · intro hx
      by_cases member : x∈left
      · exact List.mem_append_left _ member
      · exact List.mem_append_right _ ((rightData x).mpr ⟨hx,member⟩)
    · intro hx
      rcases List.mem_append.mp hx with leftMem|rightMem
      · exact ((leftData x).mp leftMem).1
      · exact ((rightData x).mp rightMem).1
  have size : host.length=left.length+right.length := by
    have lower := distinct.length_le_of_subset (fun x hx => (covers x).mp hx)
    have upper := joinedND.length_le_of_subset (fun x hx => (covers x).mpr hx)
    simp only [List.length_append] at lower upper
    omega
  let coreLeft := List.ofFn P
  let coreRight := List.ofFn Q
  have lSub : coreLeft⊆left := by
    intro x hx;obtain ⟨i,equal⟩ := List.mem_ofFn.mp hx;rw [←equal];exact pLeft i
  have rSub : coreRight⊆right := by
    intro x hx;obtain ⟨i,equal⟩ := List.mem_ofFn.mp hx;rw [←equal];exact qRight i
  have lClique : ∀ x∈coreLeft,∀ y∈coreLeft,x≠y → colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,ix⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,jy⟩ := List.mem_ofFn.mp hy
    rw [←ix,←jy]
    exact pClique i j (fun same => ne (ix.symm.trans ((congrArg P same).trans jy)))
  have rClique : ∀ x∈coreRight,∀ y∈coreRight,x≠y → colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,ix⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,jy⟩ := List.mem_ofFn.mp hy
    rw [←ix,←jy]
    exact qClique i j (fun same => ne (ix.symm.trans ((congrArg Q same).trans jy)))
  have matching := no_matching_across_extensions three colour symmetric c left right coreLeft coreRight
    (List.nodup_ofFn.mpr pi) (List.nodup_ofFn.mpr qi) lSub rSub (by simp [coreLeft]) (by simp [coreRight]) sidesApart
    lClique rClique
    (by intro x hx z hz ne;obtain ⟨i,equal⟩ := List.mem_ofFn.mp hz;rw [←equal] at ne ⊢;exact leftAttach x hx i ne)
    (by intro x hx z hz ne;obtain ⟨i,equal⟩ := List.mem_ofFn.mp hz;rw [←equal] at ne ⊢;exact rightAttach x hx i ne)
    cycleFree
  exact ⟨left,right,joinedND,covers,size,pLeft,qRight,leftAttach,rightAttach,matching⟩

#print axioms Erdos556External.TwoColourNucleusStability.extend_actual_nucleus
end Erdos556External.TwoColourNucleusStability
