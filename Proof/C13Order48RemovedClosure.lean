module
public meta import Lean.PrivateName
import all C13Order48PruneVertex
import all C13Order48TwoConnectedRims

/-! Christian Hissibini, private. Complete the low-defect terminal
closure when one vertex has been reserved. -/
namespace Erdos556External.C13Order48RemovedClosure

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13BipartiteDefects (side)
open C13Order47AttachmentSums (charge cap lone no_coexistence)
open C13Order48ShortSplice (SameSix Across)
open C13Order48TwoConnectedRims (aBridge exit_past)
open C13PathsOnDisjointSets (On)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "removedUnique48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TwoPentagonTerminalClosure name.getId))
macro "removedOnly48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47AttachmentSums name.getId))

private theorem two_owners {m : Nat} (U : Finset (Fin m)) (f : Fin m→Nat)
    (pointwise : ∀ x,f x≤2) (large : 2<(∑ x∈U,f x)) :
    ∃ x∈U,∃ y∈U,x≠y ∧ 0<f x ∧ 0<f y := by
  by_cases exist : ∃ x∈U,0<f x
  · obtain ⟨x,hx,positive⟩ := exist
    by_cases next : ∃ y∈U,x≠y ∧ 0<f y
    · obtain ⟨y,hy,ne,other⟩ := next
      exact ⟨x,hx,y,hy,ne,positive,other⟩
    have isolated (y : Fin m) (hy : y∈U) (ne : y≠x) : f y=0 :=
      Nat.eq_zero_of_not_pos (fun h=>next ⟨y,hy,ne.symm,h⟩)
    rw [(removedOnly48% Erdos556External.C13Order47AttachmentSums.one_vertex) U f hx isolated] at large
    exact False.elim (Nat.not_le_of_gt large (pointwise x))
  have zero : (∑ x∈U,f x)=0 :=
    Finset.sum_eq_zero (fun x hx=>Nat.eq_zero_of_not_pos (fun pos=>exist ⟨x,hx,pos⟩))
  omega

theorem excludes {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ z,z∈Set.range P.vertices ∨ z∈Set.range Q.vertices ∨ z∈Set.range F)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (bipartition : Fin m→Bool) (small : ∀ c,(side bipartition c).card≤20) (room : 2≤m)
    (w : Fin m) (dense : 391≤G.edgeCount)
    (edgeBound : (G.induced F F.injective).edgeCount≤345) (cutBound : count P Q≤10)
    (physical : G.edgeCount≤(G.induced F F.injective).edgeCount+10+count P Q+
      (∑ x,(charge P F x+charge Q F x)))
    (same : ∀ {x y},x≠w→y≠w→x≠y→bipartition x=bipartition y →
      SameSix (C13Order48PruneVertex.prune (relation (G.induced F F.injective)) w) x y)
    (across : ∀ {x y},x≠w→y≠w→bipartition x≠bipartition y →
      ∀ l,5≤l→l≤11→l%2=1→
        Nonempty ((C13Order48PruneVertex.prune (relation (G.induced F F.injective)) w).SimplePath l x y))
    (shortSame : ∀ {x y},x≠w→y≠w→x≠y→bipartition x=bipartition y →
      ∀ l,2≤l→l≤4→l%2=0→
        Nonempty ((C13Order48PruneVertex.prune (relation (G.induced F F.injective)) w).SimplePath l x y)) :
    False := by
  classical
  let H := relation (G.induced F F.injective)
  let K := C13Order48PruneVertex.prune H w
  let U := (Finset.univ : Finset (Fin m)).erase w
  let f := charge P F
  let g := charge Q F
  have pCap (x : Fin m) : f x≤2 := cap G P F short pc x
  have qCap (x : Fin m) : g x≤2 := cap G Q F short qc x
  have live {x : Fin m} (hx : x∈U) : x≠w := (Finset.mem_erase.mp hx).1
  have lift {x y : Fin m} {l : Nat} (pos : 0<l) (P : Nonempty (K.SimplePath l x y)) :
      Nonempty (H.SimplePath l x y) := by
    obtain ⟨P⟩ := P
    obtain ⟨Q⟩ := C13Order48PruneVertex.retained H w P pos
    exact ⟨Q.path⟩
  have shortRoutes {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y := by
    by_cases sideEq : bipartition x=bipartition y
    · exact Or.inl ⟨lift (by decide) (same (live hx) (live hy) ne sideEq 8 (by decide) (by decide) (by decide)),
        lift (by decide) (same (live hx) (live hy) ne sideEq 10 (by decide) (by decide) (by decide))⟩
    exact Or.inr (fun l lo hi odd=>lift (by omega) (across (live hx) (live hy) sideEq l (by omega) hi odd))
  have longRoutes {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
      SameSix H x y ∨ Across H x y := by
    by_cases sideEq : bipartition x=bipartition y
    · exact Or.inl (fun l lo hi even=>lift (by omega) (same (live hx) (live hy) ne sideEq l lo hi even))
    exact Or.inr (fun l lo hi odd=>lift (by omega) (across (live hx) (live hy) sideEq l lo (by omega) odd))
  let A := U∩side bipartition false
  let B := U∩side bipartition true
  have split : A∪B=U := by
    ext x
    simp only [A,B,Finset.mem_union,Finset.mem_inter,C13BipartiteDefects.member]
    cases bipartition x <;> simp
  have ASub : A⊆U := Finset.inter_subset_left
  have BSub : B⊆U := Finset.inter_subset_left
  have apartAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x hx hy
    have i := (C13BipartiteDefects.member bipartition false x).mp (Finset.mem_inter.mp hx).2
    have j := (C13BipartiteDefects.member bipartition true x).mp (Finset.mem_inter.mp hy).2
    simp_all)
  have opposed (x : Fin m) (hx : x∈A) (y : Fin m) (hy : y∈B) :
      bipartition x≠bipartition y := by
    rw [(C13BipartiteDefects.member bipartition false x).mp (Finset.mem_inter.mp hx).2,
      (C13BipartiteDefects.member bipartition true y).mp (Finset.mem_inter.mp hy).2]
    decide
  have singleRim (R : Rim G 5) (clean : Disjoint (Set.range R.vertices) (Set.range F)) :
      (∑ x∈U,charge R F x)≤20 := by
    have aSize := (Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=side bipartition false))).trans (small false)
    have bSize := (Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=side bipartition true))).trans (small true)
    have a := lone G R F short avoid clean A (fun hx hy ne=>shortRoutes (ASub hx) (ASub hy) ne)
    have b := lone G R F short avoid clean B (fun hx hy ne=>shortRoutes (BSub hx) (BSub hy) ne)
    have lose := no_coexistence A B (charge R F) (charge R F) (fun x hx y hy =>
      C13Order47AttachmentSums.opposite_rim G R F clean avoid
        (fun l lo hi odd=>lift (by omega)
          (across (live (ASub hx)) (live (BSub hy)) (opposed x hx y hy) l (by omega) hi odd)))
    rw [←split,Finset.sum_union apartAB]
    change A.card≤20 at aSize
    change B.card≤20 at bSize
    rcases lose with h|h <;> omega
  have fSum : (∑ x∈U,f x)≤20 := singleRim P pc
  have gSum : (∑ x∈U,g x)≤20 := singleRim Q qc
  have allContacts := Finset.sum_erase_add Finset.univ (fun x=>f x+g x) (Finset.mem_univ w)
  change (∑ x∈U,(f x+g x))+(f w+g w)=(∑ x,(f x+g x)) at allContacts
  rw [Finset.sum_add_distrib] at allContacts
  change G.edgeCount≤(G.induced F F.injective).edgeCount+10+count P Q+(∑ x,(f x+g x)) at physical
  have wCap : f w+g w≤4 := Nat.add_le_add (pCap w) (qCap w)
  by_cases strong : 2≤count P Q
  · obtain ⟨u,v,bridge⟩ := aBridge G P Q (by omega)
    have forbid (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈U) (ne : x≠y)
        (fx : 0<f x) (gy : 0<g y) : False := by
      obtain ⟨a,ax⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) P F fx
      obtain ⟨b,by'⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) Q F gy
      rcases longRoutes hx hy ne with even|odd
      · exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc ax by' bridge (Or.inl even))
      exact C13Order47AttachmentSums.two_bridges G P Q F apart pc qc avoid strong odd fx gy
    have contacts : (∑ x∈U,f x)+(∑ x∈U,g x)≤20 := by
      by_cases fZero : ∀ x∈U,f x=0
      · rw [Finset.sum_eq_zero fZero,Nat.zero_add];exact gSum
      by_cases gZero : ∀ x∈U,g x=0
      · rw [Finset.sum_eq_zero gZero,Nat.add_zero];exact fSum
      push Not at fZero gZero
      obtain ⟨x,hx,fx⟩ := fZero
      obtain ⟨y,hy,gy⟩ := gZero
      have same : x=y := by by_contra ne;exact forbid x hx y hy ne (Nat.pos_of_ne_zero fx) (Nat.pos_of_ne_zero gy)
      subst y
      rw [(removedOnly48% Erdos556External.C13Order47AttachmentSums.one_vertex) U f hx
        (fun z hz ne=>Nat.eq_zero_of_not_pos (fun h=>forbid z hz x hx ne h (Nat.pos_of_ne_zero gy))),
        (removedOnly48% Erdos556External.C13Order47AttachmentSums.one_vertex) U g hx
        (fun z hz ne=>Nat.eq_zero_of_not_pos (fun h=>forbid x hx z hz ne.symm (Nat.pos_of_ne_zero fx) h))]
      have one := pCap x
      have two := qCap x
      omega
    omega
  have fLarge : 2<(∑ x∈U,f x) := by omega
  have gLarge : 2<(∑ x∈U,g x) := by omega
  obtain ⟨x,hx,x',hx',xx,fx,fx'⟩ := two_owners U f pCap fLarge
  obtain ⟨y,hy,y',hy',yy,gy,gy'⟩ := two_owners U g qCap gLarge
  obtain ⟨a,ax⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) P F fx
  obtain ⟨a',ax'⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) P F fx'
  obtain ⟨b,by'⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) Q F gy
  obtain ⟨b',by''⟩ := (removedOnly48% Erdos556External.C13Order47AttachmentSums.active) Q F gy'
  have anchors (R : Rim G 5) (clean : Disjoint (Set.range R.vertices) (Set.range F))
      {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) {a b : Fin 5}
      (one : (relation G).Adj (R.vertices a) (F x)) (other : (relation G).Adj (R.vertices b) (F y)) :
      ∀ k z,z∈U→(relation G).Adj (R.vertices k) (F z)→k=a := by
    intro i z hz h
    by_cases s : z=x
    · subst z
      have first := C13TerminalPentagonAnchors.coincide G R F clean avoid (shortRoutes hx hy ne) h other
      have second := C13TerminalPentagonAnchors.coincide G R F clean avoid (shortRoutes hx hy ne) one other
      exact first.trans second.symm
    exact C13TerminalPentagonAnchors.coincide G R F clean avoid (shortRoutes hz hx s) h one
  have onlyP := anchors P pc hx hx' xx ax ax'
  have onlyQ := anchors Q qc hy hy' yy by' by''
  obtain ⟨z,hz,xz,bz⟩ : ∃ z∈U,x≠z ∧ (relation G).Adj (Q.vertices b) (F z) := by
    by_cases h : x=y
    · have eq := onlyQ b' y' hy' by''
      exact ⟨y',hy',h.trans_ne yy,eq ▸ by''⟩
    exact ⟨y,hy,h,by'⟩
  have flipped (v : Fin n) : v∈Set.range Q.vertices ∨ v∈Set.range P.vertices ∨ v∈Set.range F := by
    rcases cover v with hp|hq|h
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hq
    exact Or.inr (Or.inr h)
  have endPoint (R S : Rim G 5) (clean : Disjoint (Set.range R.vertices) (Set.range F))
      (partition : ∀ v,v∈Set.range R.vertices ∨ v∈Set.range S.vertices ∨ v∈Set.range F)
      (atR : Fin 5)
      (cross : ∀ u v,(relation G).Adj (R.vertices u) (S.vertices v)→u=atR)
      (whereLive : ∀ u v,v∈U→(relation G).Adj (R.vertices u) (F v)→u=atR) :
      ∃ u,u≠atR ∧ (relation G).Adj (R.vertices u) (F w) := by
    obtain ⟨u,v,fresh,edge⟩ := exit_past G R S F two partition clean room atR cross
    have same : v=w := by
      by_contra diff
      exact fresh (whereLive u v (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩) edge)
    exact ⟨u,fresh,same ▸ edge⟩
  have endP : ∃ u,u≠a ∧ (relation G).Adj (P.vertices u) (F w) := by
    apply endPoint P Q pc cover a _ onlyP
    intro i j edge
    by_contra new
    have routes := longRoutes hx hz xz
    exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc ax bz edge
      (routes.imp id (fun short=>⟨Or.inl (fun h=>new h.symm),short⟩)))
  have endQ : ∃ v,v≠b ∧ (relation G).Adj (Q.vertices v) (F w) := by
    apply endPoint Q P qc flipped b _ onlyQ
    intro j i edge
    by_contra new
    have routes := longRoutes hx hz xz
    exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc ax bz ((relation G).symmetric edge)
      (routes.imp id (fun short=>⟨Or.inr (fun h=>new h.symm),short⟩)))
  obtain ⟨u,neP,uw⟩ := endP
  obtain ⟨v,neQ,vw⟩ := endQ
  have pinP : F w∉Set.range P.vertices := fun h=>Set.disjoint_left.mp pc h ⟨w,rfl⟩
  have pinQ : F w∉Set.range Q.vertices := fun h=>Set.disjoint_left.mp qc h ⟨w,rfl⟩
  have saved {x y : Fin m} {l : Nat} (walk : Nonempty (K.SimplePath l x y)) (pos : 0<l) :
      Nonempty (On H l x y {z | F z≠F w}) := by
    obtain ⟨P⟩ := walk
    obtain ⟨Q⟩ := C13Order48PruneVertex.retained H w P pos
    exact ⟨⟨Q.path,fun j eq=>Q.contained j (F.injective eq)⟩⟩
  apply avoid (C13Order48ShortSplice.via_reserved G P Q F apart pc qc pinP pinQ neP.symm neQ.symm
    ax bz uw ((relation G).symmetric vw) ?_)
  by_cases sameShore : bipartition z=bipartition x
  · apply Or.inl
    intro l lo hi parity
    by_cases six : l=6
    · subst l
      exact saved (same (live hz) (live hx) xz.symm sameShore 6 (by decide) (by decide) (by decide)) (by decide)
    exact saved (shortSame (live hz) (live hx) xz.symm sameShore l lo (by omega) parity) (by omega)
  exact Or.inr (fun l lo hi parity=>saved
    (across (live hz) (live hx) sameShore l lo (by omega) parity) (by omega))

#print axioms excludes
end Erdos556External.C13Order48RemovedClosure

