module
public meta import Lean.PrivateName
import all C13AsymmetricExterior

/-! Christian Hissibini, private. Consume the marked anchors and
the two red path lengths to close either asymmetric C13 kernel. -/
namespace Erdos556External.C13ExteriorFinish

open Erdos556 CommonNeighbourPools C13AsymmetricExterior Erdos556Splices
set_option autoImplicit false

macro "finishCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CliqueForestRedPools name.getId))

theorem contradiction (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B U : List (Fin 49)) (P : Partition colour red green A B U)
    (A0 M T : List (Fin 49)) (mND : M.Nodup) (tND : T.Nodup)
    (large : 22≤P.S.length+T.length) (mSize : 4≤M.length)
    (mIn : M⊆A0) (smallIn : A0⊆A) (tIn : T⊆P.T)
    (aB : ∀ x∈A,∀ y∈B,x≠y) (outside : ∀ x∈U,x∉A ∧ x∉B)
    (mark : ∀ a∈M,2≤(neighbours P.S colour red a).length)
    (blueCap : ∀ t∈T,(neighbours A0 colour blue t).length≤1)
    (avoid : ¬MonochromaticCycle 13 colour) : False := by
  classical
  have aIn : M⊆A := fun _ hx=>smallIn (mIn hx)
  have aOut (a : Fin 49) (ha : a∈M) : a∉P.S ∧ a∉B :=
    ⟨fun hs=>(outside a (P.sInside hs)).1 (aIn ha),fun hb=>aB a (aIn ha) a hb rfl⟩
  have tOut (t : Fin 49) (ht : t∈T) : t∉P.S ∧ t∉B :=
    ⟨fun hs=>P.apartST t hs (tIn ht),(outside t (P.tInside (tIn ht))).2⟩
  have tNeA (t : Fin 49) (ht : t∈T) (a : Fin 49) (ha : a∈M) : t≠a :=
    fun eq=>(outside t (P.tInside (tIn ht))).1 (eq.symm ▸ aIn ha)
  have redStock (t : Fin 49) (ht : t∈T) : 3≤(neighbours M colour red t).length := by
    have greenNone (a : Fin 49) (ha : a∈M) : colour t a≠green :=
      P.noGreenAT t (List.mem_append_right _ (tIn ht)) a (List.mem_append_left _ (aIn ha)) (tNeA t ht a ha)
    have zero := CliqueForestRedPools.no_green_count colour green M t greenNone
    have bCap : (neighbours M colour blue t).length≤(neighbours A0 colour blue t).length := by
      apply (List.Nodup.length_le_of_subset (mND.filter _))
      intro x hx
      have data : x∈M ∧ colour t x=blue := by simpa [neighbours] using hx
      simpa [neighbours] using And.intro (mIn data.1) data.2
    have degree := (finishCountFact% Erdos556External.CliqueForestRedPools.degree_cover)
      colour red green blue rg rb gb M t
    have blueDegree := blueCap t ht
    omega
  have support_ne {g : Nat} (p : OddWindows.Path (fun x y=>colour x y=red) g)
      (support : ∀ i,p.vertex i∈P.S ∨ p.vertex i∈B)
      {z : Fin 49} (out : z∉P.S ∧ z∉B) (i : Fin g) : p.vertex i≠z := fun eq=>
    (support i).elim (fun h=>out.1 (eq ▸ h)) (fun h=>out.2 (eq ▸ h))
  have noRedCross (t : Fin 49) (ht : t∈T) (s : Fin 49) (hs : s∈P.S) : colour t s≠red := by
    intro edge
    obtain ⟨a,ha,_⟩ := ThreeTransitions.chooseFresh (neighbours M colour red t) [] (mND.filter _)
      (by have load := redStock t ht;simp;omega)
    have aData : a∈M ∧ colour t a=red := by simpa [neighbours] using ha
    obtain ⟨z,hz,fresh⟩ := ThreeTransitions.chooseFresh (neighbours P.S colour red a) [s] (P.sND.filter _)
      (by have load := mark a aData.1;simp;omega)
    have zData : z∈P.S ∧ colour a z=red := by simpa [neighbours] using hz
    have distinct : s≠z := fun eq=>fresh (by simp [eq])
    obtain ⟨p,first,last,whereIn⟩ := P.redPaths 6 (by decide) (by decide) s hs z zData.1 distinct
    let q : OddWindows.Path (fun x y=>colour x y=red) 2 := IndexedPaths.ofList [a,t]
      (show Simple (fun x y=>colour x y=red) [a,t] from
        ⟨by simp [(tNeA t ht a aData.1).symm],.cons ((symm a t).trans aData.2) (.single t)⟩) rfl
    have disjoint (i : Fin 11) (j : Fin 2) : p.vertex i≠q.vertex j := by
      have inPair : q.vertex j=a ∨ q.vertex j=t := by
        have mem : q.vertex j∈[a,t] := List.getElem_mem _
        simpa using mem
      rcases inPair with eq|eq
      · rw [eq]
        exact support_ne p whereIn (aOut a aData.1) i
      rw [eq]
      exact support_ne p whereIn (tOut t ht) i
    apply avoid
    refine OddReturn.closePaths colour red (by decide) (by decide) p q disjoint ?_ ?_
    · change colour (p.vertex ⟨10,_⟩) a=red
      rw [last]
      exact (symm z a).trans zData.2
    change colour t (p.vertex ⟨0,_⟩)=red
    rwa [first]
  have redEdge : ∃ t∈T,∃ w∈T,t≠w ∧ colour t w=red := by
    by_contra! noEdge
    have nd : (P.S++T).Nodup := List.nodup_append.mpr ⟨P.sND,tND,fun x hx y hy eq=>
      P.apartST x hx (tIn (eq.symm ▸ hy))⟩
    have size := C13StableCapTwentyOne.stable_cap colour symm avoid red (P.S++T).toFinset (by
      intro x hx y hy edge
      rcases List.mem_append.mp (List.mem_toFinset.mp hx) with xS|xT
      · rcases List.mem_append.mp (List.mem_toFinset.mp hy) with yS|yT
        · exact P.noRedS x xS y yS edge.1 edge.2
        exact noRedCross y yT x xS ((symm y x).trans edge.2)
      rcases List.mem_append.mp (List.mem_toFinset.mp hy) with yS|yT
      · exact noRedCross x xT y yS edge.2
      exact noEdge x xT y yT edge.1 edge.2)
    rw [List.toFinset_card_of_nodup nd,List.length_append] at size
    omega
  obtain ⟨t,ht,w,hw,tw,edge⟩ := redEdge
  obtain ⟨a,ha,_⟩ := ThreeTransitions.chooseFresh (neighbours M colour red t) [] (mND.filter _)
    (by have load := redStock t ht;simp;omega)
  obtain ⟨b,hb,freshB⟩ := ThreeTransitions.chooseFresh (neighbours M colour red w) [a] (mND.filter _)
    (by have load := redStock w hw;simp;omega)
  have ab : a≠b := fun eq=>freshB (by simp [eq])
  have aData : a∈M ∧ colour t a=red := by simpa [neighbours] using ha
  have bData : b∈M ∧ colour w b=red := by simpa [neighbours] using hb
  obtain ⟨x,hx,_⟩ := ThreeTransitions.chooseFresh (neighbours P.S colour red a) [] (P.sND.filter _)
    (by have load := mark a aData.1;simp;omega)
  obtain ⟨y,hy,freshY⟩ := ThreeTransitions.chooseFresh (neighbours P.S colour red b) [x] (P.sND.filter _)
    (by have load := mark b bData.1;simp;omega)
  have xy : x≠y := fun eq=>freshY (by simp [eq])
  have xData : x∈P.S ∧ colour a x=red := by simpa [neighbours] using hx
  have yData : y∈P.S ∧ colour b y=red := by simpa [neighbours] using hy
  obtain ⟨p,first,last,whereIn⟩ := P.redPaths 5 (by decide) (by decide) x xData.1 y yData.1 xy
  let q : OddWindows.Path (fun x y=>colour x y=red) 4 := IndexedPaths.ofList [b,w,t,a]
    (show Simple (fun x y=>colour x y=red) [b,w,t,a] from
      ⟨by simp [(tNeA w hw b bData.1).symm,(tNeA t ht b bData.1).symm,ab.symm,
          tw.symm,tNeA w hw a aData.1,tNeA t ht a aData.1],
        .cons ((symm b w).trans bData.2) (.cons ((symm w t).trans edge) (.cons aData.2 (.single a)))⟩) rfl
  have disjoint (i : Fin 9) (j : Fin 4) : p.vertex i≠q.vertex j := by
    have inChain : q.vertex j=b ∨ q.vertex j=w ∨ q.vertex j=t ∨ q.vertex j=a := by
      have mem : q.vertex j∈[b,w,t,a] := List.getElem_mem _
      simpa using mem
    rcases inChain with eq|eq|eq|eq
    · rw [eq];exact support_ne p whereIn (aOut b bData.1) i
    · rw [eq];exact support_ne p whereIn (tOut w hw) i
    · rw [eq];exact support_ne p whereIn (tOut t ht) i
    rw [eq];exact support_ne p whereIn (aOut a aData.1) i
  apply avoid
  refine OddReturn.closePaths colour red (by decide) (by decide) p q disjoint ?_ ?_
  · change colour (p.vertex ⟨8,_⟩) b=red
    rw [last]
    exact (symm y b).trans yData.2
  change colour a (p.vertex ⟨0,_⟩)=red
  rw [first]
  exact xData.2

#print axioms contradiction
end Erdos556External.C13ExteriorFinish
