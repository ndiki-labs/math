module
import all Erdos556External.TwoColourStabilityCleaning
import all Erdos556External.NucleusRecruitment
import all Erdos556External.NucleusCutPaths
import all Erdos556External.ConsecutiveCycleUpper
import all Erdos556External.CleanedBluePalette

/-! Christian Hissibini, private. One strong side of a cut suffices once
m vertices see it in the same two-colour palette. The witnesses need not
have any prescribed colours on their mutual pairs. -/
namespace Erdos556External.OddSingleShore
open Erdos556 RamseyC9 DistinctRepresentatives TwoColourStabilityCleaning
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {c d : Fin 3}

private theorem close_pair (six : 6≤m) (sym : ∀ x y,colour x y=colour y x)
    (A : Fin m→Fin N) (B : Fin (m+1)→Fin N)
    (ai : Function.Injective A) (bi : Function.Injective B)
    (apart : ∀ i j,A i≠B j) (cut : ∀ i j,colour (A i) (B j)=d)
    (x y : Fin N) (diff : x≠y) (edge : colour x y=d)
    (ax : ∀ i,A i≠x) (ay : ∀ i,A i≠y)
    (bx : ∀ j,B j≠x) (by' : ∀ j,B j≠y)
    (u v : Fin (m+1)) (different : u≠v)
    (xu : colour x (B u)=d) (yv : colour y (B v)=d) :
    MonochromaticCycle (2*m+1) colour := by
  let G:=colourGraph colour sym d
  obtain ⟨P,inside⟩:=NucleusCutPaths.same_side (d:=m-1) G (by omega) (by omega) (by omega)
    B A bi ai (fun i j=>(apart j i).symm) (fun i j=>⟨(apart j i).symm,(sym _ _).trans (cut j i)⟩)
    u v different
  have fresh {w} (a : ∀ i,A i≠w) (b : ∀ i,B i≠w) : ∀ i,P.vertex i≠w := by
    intro i
    rcases inside i with ⟨j,h⟩|⟨j,h⟩
    · rw [h];exact b _
    rw [h];exact a _
  let Q:=P.snoc y (fresh ay by') ⟨by' v,(sym _ _).trans yv⟩
  have clean : ∀ i,Q.vertex i≠x := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Q,Graph.SimplePath.snoc,Fin.lastCases_last] using diff.symm
    | cast i =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      exact fresh ax bx i
  let R:=Q.snoc x clean ⟨diff.symm,(sym _ _).trans edge⟩
  have cycle : ExteriorBlockReduction.ContainsExact G (2*(m-1)+1+1+1) :=
    ⟨R.vertex,R.injective,G.cycle_embedding_of_closed_path R ⟨(bx u).symm,xu⟩⟩
  rw [show 2*(m-1)+1+1+1=2*m+1 by omega] at cycle
  obtain ⟨C,once,rim⟩:=cycle
  exact ⟨C,once,d,fun i=>(rim i).2⟩

private theorem from_nucleus (six : 6≤m) (sym : ∀ x y,colour x y=colour y x)
    (cd : c≠d) (U T : List (Fin N)) (nd : U.Nodup) (td : T.Nodup)
    (sub : U⊆T) (large : 3*m+1≤U.length) (many : 4*m+1≤T.length)
    (palette : ∀ x∈T,∀ y∈U,x≠y→colour x y=c ∨ colour x y=d)
    (A : Fin m→Fin N) (B : Fin (m+1)→Fin N)
    (ai : Function.Injective A) (bi : Function.Injective B)
    (aIn : ∀ i,A i∈U) (bIn : ∀ j,B j∈U) (apart : ∀ i j,A i≠B j)
    (clA : ∀ i j,i≠j→colour (A i) (A j)=c) (clB : ∀ i j,i≠j→colour (B i) (B j)=c)
    (cut : ∀ i j,colour (A i) (B j)=d)
    (no : ¬MonochromaticCycle (2*m+1) colour) : False := by
  classical
  let C:=List.ofFn A
  let D:=List.ofFn B
  have cND : C.Nodup :=List.nodup_ofFn.mpr ai
  have dND : D.Nodup :=List.nodup_ofFn.mpr bi
  have cSize : C.length=m:=by simp [C]
  have dSize : D.length=m+1:=by simp [D]
  let R:=T.filter (fun x=>decide (∀ j,x≠B j→colour x (B j)=c))
  let L:=available T R
  have rND : R.Nodup:=td.filter _
  have lND : L.Nodup:=td.filter _
  have rmem (x) : x∈R ↔ x∈T ∧ ∀ j,x≠B j→colour x (B j)=c := by simp [R]
  have lmem (x) : x∈L ↔ x∈T ∧ x∉R:=mem_available _ _ _
  have bR (i) : B i∈R := (rmem _).mpr ⟨sub (bIn i),fun j h=>clB i j (fun e=>h (congrArg B e))⟩
  have aL (i) : A i∈L := by
    let j : Fin (m+1):=0
    exact (lmem _).mpr ⟨sub (aIn i),fun h=>cd (((rmem _).mp h).2 j (apart i j) |>.symm.trans (cut i j))⟩
  have left : C⊆L := by
    intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact aL i
  have right : D⊆R := by
    intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact bR i
  have separate : ∀ x∈L,∀ y∈R,x≠y := by
    rintro x hx _ hy rfl
    exact ((lmem _).mp hx).2 hy
  have cliqueA : ∀ x∈C,∀ y∈C,x≠y→colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
    exact clA i j (fun e=>ne (congrArg A e))
  have cliqueB : ∀ x∈D,∀ y∈D,x≠y→colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
    exact clB i j (fun e=>ne (congrArg B e))
  have attachR : ∀ x∈R,∀ y∈D,x≠y→colour x y=c := by
    intro x hx y hy ne
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
    exact ((rmem _).mp hx).2 j ne
  have rightBound := large_core_extension_cap (by omega : 2≤m) colour sym c R D rND dND dSize cliqueB attachR no
  have contact (x) (hx : x∈L) : ∃ j,colour x (B j)=d := by
    obtain ⟨inside,out⟩ := (lmem _).mp hx
    by_contra! none
    exact out ((rmem _).mpr ⟨inside,fun j ne=>(palette x inside _ (bIn j) ne).resolve_right (none j)⟩)
  have attachL : ∀ x∈L,∀ y∈C,x≠y→colour x y=c := by
    intro x hx y hy ne
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy
    by_cases old : x∈C
    · exact cliqueA x old _ hy ne
    rcases palette x ((lmem _).mp hx).1 _ (aIn i) ne with good|bad
    · exact good
    obtain ⟨j,edge⟩:=contact x hx
    obtain ⟨v,once,rim⟩:=PathCyclePrimitives.opposite_attachment_cycle (by omega : 2≤m)
      (colourGraph colour sym d) A B ai bi apart (fun i j=>⟨apart i j,cut i j⟩) (by omega) (by omega) x
      (fun k e=>old (List.mem_ofFn.mpr ⟨k,e⟩)) (fun k=>(separate x hx _ (bR k)).symm) i j
      ⟨ne,bad⟩ ⟨(separate _ hx _ (bR j)).symm,(sym _ _).trans edge⟩
    exact (no ⟨v,once,d,fun k=>(rim k).2⟩).elim
  have clean:=TwoColourNucleusStability.no_matching_across_extensions (by omega : 3≤m) colour sym c L R C D
    cND dND left right (by omega) (by omega) separate cliqueA cliqueB attachL attachR no
  let W:=available L C
  have room : m+1≤W.length := by
    have h:=available_budget T R td
    have j:=available_budget L C lND
    change T.length≤L.length+R.length at h
    change L.length≤W.length+C.length at j
    omega
  have existsU : ∃ x∈W,x∈U := by
    by_contra none
    have cover : U⊆R++C := by
      intro x hx
      by_cases haveR : x∈R
      · exact List.mem_append_left _ haveR
      by_cases haveC : x∈C
      · exact List.mem_append_right _ haveC
      exact (none ⟨x,(mem_available _ _ _).mpr ⟨(lmem _).mpr ⟨sub hx,haveR⟩,haveC⟩,hx⟩).elim
    have lim:=nd.length_le_of_subset cover
    rw [List.length_append] at lim;omega
  obtain ⟨x,xw,xu⟩:=existsU
  have wnd : W.Nodup :=lND.filter _
  let a:=W[0]'(by omega)
  let b:=W[1]'(by omega)
  have ab : a≠b:=fun e=>by
    have same:=wnd.eq_of_getElem_eq (by omega : 0<W.length) (by omega : 1<W.length) e
    omega
  obtain ⟨y,yw,xy⟩ : ∃ y∈W,x≠y := by
    by_cases e:x=a
    · exact ⟨b,List.getElem_mem _,e ▸ ab⟩
    exact ⟨a,List.getElem_mem _,e⟩
  have inW (z) (hz : z∈W) : z∈L ∧ z∉C:=(mem_available _ _ _).mp hz
  have xl := (inW _ xw).1
  have yl := (inW _ yw).1
  have diff : ∀ u∈W,∀ v∈C,u≠v :=fun _ h _ g e=>(inW _ h).2 (e.symm ▸ g)
  have edge : colour x y=d := by
    rw [sym]
    apply (palette y ((lmem _).mp yl).1 x xu xy.symm).resolve_left
    intro bad
    exact no (cycle_from_internal_edge (by omega : 2≤m) colour sym c W C wnd cND diff
      (fun u hu v hv=>attachL _ (inW _ hu).1 _ hv (diff _ hu _ hv)) room (by omega) y x yw xw xy.symm bad)
  obtain ⟨u,xhit⟩:=contact x xl
  obtain ⟨v,yhit⟩:=contact y yl
  have forbid (i j : Fin (m+1)) (ij : i≠j) (f : colour x (B i)=d) (g : colour y (B j)=d) : False :=
    no (close_pair six sym A B ai bi apart cut x y xy edge
      (fun k=>(diff x xw _ (List.mem_ofFn.mpr ⟨k,rfl⟩)).symm)
      (fun k=>(diff y yw _ (List.mem_ofFn.mpr ⟨k,rfl⟩)).symm)
      (fun k=>(separate x xl _ (bR k)).symm) (fun k=>(separate y yl _ (bR k)).symm)
      i j ij f g)
  by_cases uv : u=v
  · subst v
    obtain ⟨i,j,iu,ju,ij⟩ : ∃ i j : Fin (m+1),i≠u ∧ j≠u ∧ i≠j := by
      by_cases h : u.val≤1
      · exact ⟨⟨2,by omega⟩,⟨3,by omega⟩,by intro h0;have:=congrArg Fin.val h0;simp at this;omega,by intro h0;have:=congrArg Fin.val h0;simp at this;omega,by intro h0;have:=congrArg Fin.val h0;simp at this⟩
      exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h0;have:=congrArg Fin.val h0;simp at this;omega,by intro h0;have:=congrArg Fin.val h0;simp at this;omega,by intro h0;have:=congrArg Fin.val h0;simp at this⟩
    have a1 := (palette x ((lmem _).mp xl).1 _ (bIn i) (separate _ xl _ (bR i))).resolve_right
      (fun f=>forbid i u iu f yhit)
    have a2 := (palette y ((lmem _).mp yl).1 _ (bIn j) (separate _ yl _ (bR j))).resolve_right
      (fun g=>forbid u j ju.symm xhit g)
    exact (clean x xl _ (bR i) y yl _ (bR j) a1 a2).elim xy (fun h=>ij (bi h))
  exact forbid u v uv xhit yhit

theorem impossible (six : 6≤m) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (U T : List (Fin N)) (nd : U.Nodup) (td : T.Nodup)
    (sub : U⊆T) (large : 3*m+1≤U.length) (many : 4*m+1≤T.length)
    (clear : ∀ x∈T,∀ y∈U,x≠y→colour x y≠blue)
    (no : ¬MonochromaticCycle (2*m+1) colour) : False := by
  have colours : ∀ b : Fin 3,∃ c d : Fin 3,c≠d ∧ c≠b ∧ d≠b:=by decide
  obtain ⟨r,g,rg,rb,gb⟩:=colours blue
  have palette : ∀ x∈T,∀ y∈U,x≠y→colour x y=r ∨ colour x y=g := by
    intro x hx y hy ne
    exact CleanedBluePalette.remaining_two_colours r g blue _ rg rb gb (clear x hx y hy ne)
  obtain ⟨A,B,ai,bi,aIn,bIn,apart,config⟩:=
    NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper (by omega : 2≤m)
      (AlternatingCycleWindow.upper_of_six six) U nd large colour sym r g
      (fun x hx=>palette x (sub hx)) no
  rcases config with ⟨a,b,k⟩ | ⟨a,b,k⟩
  · exact from_nucleus six sym rg U T nd td sub large many palette A B ai bi aIn bIn apart a b k no
  exact from_nucleus six sym rg.symm U T nd td sub large many
    (fun x hx y hy e=>(palette x hx y hy e).symm) A B ai bi aIn bIn apart a b k no

#print axioms impossible
end Erdos556External.OddSingleShore
