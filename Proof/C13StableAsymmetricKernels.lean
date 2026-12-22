module
public meta import Lean.PrivateName
import all C13AsymmetricClosure
import all C13CliqueBlueAttachmentCaps
import all C13StableCapFromTwoKernels

/-! Christian Hissibini, private. Finish the two asymmetric stable
kernels and return the full independence bound to the actual colouring. -/
namespace Erdos556External.C13StableAsymmetricKernels

open Erdos556 CommonNeighbourPools DistinctRepresentatives C13NearCutExterior
open C13StableCapFromTwoKernels (KernelExclusion)
set_option autoImplicit false

macro "stableSmallFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StableCapTwentyOne name.getId))

macro "stableCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CliqueForestRedPools name.getId))

private theorem exterior (A B : List (Fin 49)) (size : A.length+B.length=21) :
    ∃ U : List (Fin 49),U.Nodup ∧ U.length=28 ∧ ∀ u∈U,u∉A ∧ u∉B := by
  let E := available (List.finRange 49) (A++B)
  let U := E.take 28
  have budget := available_budget (List.finRange 49) (A++B) (List.nodup_finRange _)
  have cover : 49≤E.length+21 := by simpa [E,List.length_append,size] using budget
  refine ⟨U,((List.nodup_finRange _).filter _).take,by simp [U,Nat.min_eq_left (show 28≤E.length by omega)],?_⟩
  intro u hu
  have missed := ((mem_available u (List.finRange 49) (A++B)).mp (List.mem_of_mem_take hu)).2
  exact ⟨fun h=>missed (List.mem_append_left _ h),fun h=>missed (List.mem_append_right _ h)⟩

private theorem chosenGreen (colour : EdgeColouring 49) (green : Fin 3) (B : List (Fin 49))
    (nd : B.Nodup) (q : Fin 49)
    (reps : ∃ v∈B,∃ w∈B,v≠w ∧ colour q v=green ∧ colour q w=green) :
    2≤(neighbours B colour green q).length := by
  classical
  obtain ⟨v,hv,w,hw,ne,gv,gw⟩ := reps
  let R := neighbours B colour green q
  have fit : ({v,w} : Finset (Fin 49))⊆R.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|same
    · exact List.mem_toFinset.mpr (by simp [R,neighbours,hv,gv])
    obtain rfl := Finset.mem_singleton.mp same
    exact List.mem_toFinset.mpr (by simp [R,neighbours,hw,gw])
  have result := Finset.card_le_card fit
  have rND : R.Nodup := nd.filter _
  rw [List.toFinset_card_of_nodup rND,show ({v,w} : Finset (Fin 49)).card=2 by simp [ne]] at result
  exact result

theorem eight_twelve : KernelExclusion 8 12 := by
  intro colour symm red green blue rg rb gb A B q both aSize bSize aClique bClique cut noRed
  classical
  by_contra avoid
  have ⟨qOut,all⟩ := List.nodup_cons.mp both
  have ⟨aND,bND,apart⟩ := List.nodup_append.mp all
  have qOutA : q∉A := fun h=>qOut (List.mem_append_left _ h)
  have qOutB : q∉B := fun h=>qOut (List.mem_append_right _ h)
  obtain ⟨newND,newClique,limited⟩ := C13StableKernelLargeSide.reinsert colour symm red green blue rg rb gb
    A B aND bND (by omega) bSize apart aClique bClique cut q qOutA qOutB
    (fun x hx=>noRed x (List.mem_append_left _ hx)) (fun x hx=>noRed x (List.mem_append_right _ hx)) avoid
  obtain ⟨u,hu,v,hv,uv,gu,gv⟩ := (stableSmallFact% Erdos556External.C13StableCapTwentyOne.two_green)
    colour green q B bND (by omega) limited
  let G := RamseyC9.colourGraph colour symm green
  have more : ∃ u∈B,∃ v∈B,u≠v ∧ G.Adj q u ∧ G.Adj q v :=
    ⟨u,hu,v,hv,uv,⟨fun eq=>qOutB (eq.symm ▸ hu),gu⟩,⟨fun eq=>qOutB (eq.symm ▸ hv),gv⟩⟩
  obtain ⟨_,within,cross⟩ := C13NearCliqueCutPaths.actual_routes G q A B aND bND qOutA qOutB
    (by omega) (by omega) apart (fun x hx y hy=>⟨apart x hx y hy,cut x hx y hy⟩) more
  let D := q::A
  have dSize : D.length=9 := by simp [D,aSize]
  have dApart (x : Fin 49) (hx : x∈D) (y : Fin 49) (hy : y∈B) : x≠y := by
    rcases List.mem_cons.mp hx with rfl|old
    · exact fun eq=>qOutB (eq.symm ▸ hy)
    exact apart x old y hy
  have greenStock (x : Fin 49) (hx : x∈D) : 2≤(neighbours B colour green x).length := by
    rcases List.mem_cons.mp hx with same|old
    · subst x
      exact chosenGreen colour green B bND q ⟨u,hu,v,hv,uv,gu,gv⟩
    have complete : neighbours B colour green x=B := List.filter_eq_self.mpr (fun y hy=>by simp [cut x old y hy])
    rw [complete,bSize]
    decide
  obtain ⟨U,uND,uSize,outside⟩ := exterior D B (by omega)
  have blueCap (z : Fin 49) (hz : z∈U) : (neighbours B colour blue z).length≤1 :=
    C13CliqueBlueAttachmentCaps.full_clique colour symm blue B bND bSize bClique avoid z (outside z hz).2
  exact avoid (C13AsymmetricClosure.cycle colour symm red green blue rg rb gb D B U A
    newND bND uND dSize (by omega) uSize newClique bClique dApart outside aND (by omega)
    (fun _ h=>List.mem_cons_of_mem _ h) cut greenStock blueCap cross within)

theorem nine_eleven : KernelExclusion 9 11 := by
  intro colour symm red green blue rg rb gb A B q both aSize bSize aClique bClique cut noRed
  classical
  by_contra avoid
  have ⟨qOut,all⟩ := List.nodup_cons.mp both
  have ⟨aND,bND,apart⟩ := List.nodup_append.mp all
  have qOutA : q∉A := fun h=>qOut (List.mem_append_left _ h)
  have qOutB : q∉B := fun h=>qOut (List.mem_append_right _ h)
  have qGreenCap : (neighbours B colour green q).length≤1 := by
    by_contra! many
    rcases CliqueKernelPaths.no_green_side (by decide : 2≤6) colour symm green A B aND bND
      (by omega) (by omega) apart cut avoid q qOutA qOutB with left|right
    · have allBlue (x : Fin 49) (hx : x∈A) : colour q x=blue :=
        ((CliqueKernelClosure.colour_palette red green blue (colour q x) rg rb gb).resolve_left
          (noRed x (List.mem_append_left _ hx))).resolve_left (left x hx)
      have cl (x : Fin 49) (hx : x∈q::A) (y : Fin 49) (hy : y∈q::A) (ne : x≠y) : colour x y=blue := by
        rcases List.mem_cons.mp hx with same|oldX
        · subst x
          rcases List.mem_cons.mp hy with same|oldY
          · subst y
            exact (ne rfl).elim
          exact allBlue y oldY
        rcases List.mem_cons.mp hy with same|oldY
        · subst y
          exact (symm x q).trans (allBlue x oldX)
        exact aClique x oldX y oldY ne
      have newApart (x : Fin 49) (hx : x∈q::A) (y : Fin 49) (hy : y∈B) : x≠y := by
        rcases List.mem_cons.mp hx with rfl|old
        · exact fun eq=>qOutB (eq.symm ▸ hy)
        exact apart x old y hy
      obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours B colour green q) []
        (bND.filter _) (by simp;omega)
      obtain ⟨v,hv,fresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour green q) [u]
        (bND.filter _) (by simp;omega)
      have uv : u≠v := fun eq=>fresh (by simp [eq])
      have uData : u∈B ∧ colour q u=green := by simpa [neighbours] using hu
      have vData : v∈B ∧ colour q v=green := by simpa [neighbours] using hv
      exact avoid (C13NearCliques.cycle (by decide) colour symm red green blue rg rb gb
        q A B (List.nodup_cons.mpr ⟨qOutA,aND⟩) bND newApart (by simp [aSize]) (by omega) cl bClique cut
        ⟨u,uData.1,v,vData.1,uv,uData.2,vData.2⟩)
    have no := CliqueForestRedPools.no_green_count colour green B q right
    omega
  have qBlue : 4≤(neighbours B colour blue q).length := by
    have no := CliqueForestRedPools.no_green_count colour red B q (fun x hx=>noRed x (List.mem_append_right _ hx))
    have paid := (stableCountFact% Erdos556External.CliqueForestRedPools.degree_cover)
      colour red green blue rg rb gb B q
    omega
  obtain ⟨U,uND,uSize,uOut⟩ := exterior (q::A) B (by simp [aSize,bSize])
  have outside (x : Fin 49) (hx : x∈U) : x∉A ∧ x∉B :=
    ⟨fun h=>(uOut x hx).1 (List.mem_cons_of_mem _ h),(uOut x hx).2⟩
  have blueCap (x : Fin 49) (hx : x∈U) : (neighbours B colour blue x).length≤1 :=
    C13CliqueBlueAttachmentCaps.with_extra colour symm blue B bND bSize bClique avoid
      q x qOutB (uOut x hx).2 (fun eq=>(uOut x hx).1 (eq ▸ List.mem_cons_self ..)) qBlue
  let G := RamseyC9.colourGraph colour symm green
  have greenStock (x : Fin 49) (hx : x∈A) : 2≤(neighbours B colour green x).length := by
    have complete : neighbours B colour green x=B := List.filter_eq_self.mpr (fun y hy=>by simp [cut x hx y hy])
    rw [complete,bSize]
    decide
  have cross : Across G A B := fun x hx y hy=>
    C13NearCliqueCutPaths.opposite_complete (k:=5) G A B aND bND (by decide) (by omega) (by omega)
      apart (fun x hx y hy=>⟨apart x hx y hy,cut x hx y hy⟩) hx hy
  have within : Within G A B := by
    intro x hx y hy ne
    obtain ⟨p⟩ := C13NearCliqueCutPaths.same_complete (k:=5) G B A bND aND (by decide) (by omega) (by omega)
      (fun x hx a ha=>(apart a ha x hx).symm)
      (fun x hx a ha=>⟨(apart a ha x hx).symm,(symm x a).trans (cut a ha x hx)⟩) hx hy ne
    exact ⟨⟨p.val,fun i=>(p.property i).symm⟩⟩
  exact avoid (C13AsymmetricClosure.cycle colour symm red green blue rg rb gb A B U A
    aND bND uND aSize (by omega) uSize aClique bClique apart outside aND (by omega)
    (fun _ h=>h) cut greenStock blueCap cross within)

theorem stable_cap (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬MonochromaticCycle 13 colour) (red : Fin 3) :
    C13BipartiteBlock.StableCap (RamseyC9.colourGraph colour symm red) 20 :=
  C13StableCapFromTwoKernels.stable_cap eight_twelve nine_eleven colour symm avoid red

set_option pp.fullNames true in
#check @stable_cap
#print axioms eight_twelve
#print axioms nine_eleven
#print axioms stable_cap

end Erdos556External.C13StableAsymmetricKernels
