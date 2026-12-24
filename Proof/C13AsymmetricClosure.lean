module
import all C13ExteriorMarking
import all C13ExteriorFinish

/-! Christian Hissibini, private. Recruit the insertion forest and
marked anchors and consume the actual asymmetric exterior partition. -/
namespace Erdos556External.C13AsymmetricClosure

open Erdos556 CommonNeighbourPools DistinctRepresentatives C13NearCutExterior
set_option autoImplicit false

theorem cycle (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B U L : List (Fin 49)) (aND : A.Nodup) (bND : B.Nodup) (uND : U.Nodup)
    (aSize : A.length=9) (bSize : 11≤B.length ∧ B.length≤12) (uSize : U.length=28)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (apart : ∀ x∈A,∀ y∈B,x≠y) (outside : ∀ x∈U,x∉A ∧ x∉B)
    (lND : L.Nodup) (lSize : 7≤L.length) (lSub : L⊆A)
    (cut : ∀ x∈L,∀ y∈B,colour x y=green)
    (greenStock : ∀ x∈A,2≤(neighbours B colour green x).length)
    (blueCap : ∀ x∈U,(neighbours B colour blue x).length≤1)
    (cross : Across (RamseyC9.colourGraph colour symm green) A B)
    (within : Within (RamseyC9.colourGraph colour symm green) A B) :
    MonochromaticCycle 13 colour := by
  classical
  by_contra avoid
  obtain ⟨P⟩ := C13AsymmetricExterior.recruit colour symm red green blue rg rb gb
    A B U aND bND uND aSize bSize.1 uSize outside aClique blueCap cross within avoid
  let X := A++P.T
  let V := P.S.filter (fun x=>decide (2≤(neighbours X colour green x).length))
  have vCap : V.length≤9 := C13StrongExteriorCap.bound colour symm red green blue rg rb gb
    A B U P L lND lSize lSub bND bSize apart cut greenStock bClique outside blueCap avoid
  have jAvoid : ¬MonochromaticCycle (A.length+4) colour := by rw [aSize];exact avoid
  obtain ⟨j,F,A0,jSize,nd,inside,aOrder,aCap⟩ :=
    CliqueForestMaximal.recruit_representatives colour symm blue A U aND aClique
      (by decide : 0<4) (by omega) jAvoid
  let H := available (available P.S V) F.witnesses
  let T := available P.T F.witnesses
  have hND : H.Nodup := (P.sND.filter _).filter _
  have tND : T.Nodup := P.tND.filter _
  have left := available_budget P.S V P.sND
  have removed := available_budget (available P.S V) F.witnesses (P.sND.filter _)
  have right := available_budget P.T F.witnesses P.tND
  have sLower := P.zSize.trans (P.zND.length_le_of_subset P.zInside)
  have tickets := F.witnessOrder
  have union := P.order
  have hSize : 4≤H.length := by change _≤H.length+_ at removed;omega
  have sumSize : 22≤P.S.length+T.length := by change _≤T.length+_ at right;omega
  have hInfo (h : Fin 49) (hh : h∈H) : h∈P.S ∧ h∉V ∧ h∉F.witnesses := by
    have one := (mem_available h (available P.S V) F.witnesses).mp hh
    have two := (mem_available h P.S V).mp one.1
    exact ⟨two.1,two.2,one.2⟩
  have hBlue (h : Fin 49) (hh : h∈H) : (neighbours A0 colour blue h).length≤1 := by
    have data := hInfo h hh
    have real := P.sInside data.1
    exact aCap h real (outside h real).1 data.2.2
  have hGreen (h : Fin 49) (hh : h∈H) : (neighbours A0 colour green h).length≤1 := by
    have data := hInfo h hh
    have atMost : (neighbours X colour green h).length≤1 := by
      by_contra! two
      have heavy : 2≤(neighbours X colour green h).length := by omega
      exact data.2.1 (by simp [V,data.1,heavy])
    apply le_trans _ atMost
    apply (List.Nodup.length_le_of_subset (nd.filter _))
    intro x hx
    have edge : x∈A0 ∧ colour h x=green := by simpa [neighbours] using hx
    have belongs : x∈X := List.mem_append_left P.T (inside edge.1)
    simpa [neighbours] using And.intro belongs edge.2
  have tInfo (t : Fin 49) (ht : t∈T) : t∈P.T ∧ t∉F.witnesses :=
    (mem_available t P.T F.witnesses).mp ht
  have tBlue (t : Fin 49) (ht : t∈T) : (neighbours A0 colour blue t).length≤1 := by
    have data := tInfo t ht
    have real := P.tInside data.1
    exact aCap t real (outside t real).1 data.2
  let M := A0.filter (fun x=>decide (2≤(neighbours P.S colour red x).length))
  have marked : A0.length-2≤M.length :=
    C13ExteriorMarking.count colour symm red green blue rg rb gb A0 P.S H nd P.sND hND hSize
      (fun h hh=>(hInfo h hh).1) hBlue hGreen
  exact C13ExteriorFinish.contradiction colour symm red green blue rg rb gb A B U P A0 M T
    (nd.filter _) tND sumSize (by omega)
    (fun _ h=>(List.mem_filter.mp h).1) inside (fun t ht=>(tInfo t ht).1) apart outside
    (fun a h=>of_decide_eq_true (List.mem_filter.mp h).2) tBlue avoid

#print axioms cycle
end Erdos556External.C13AsymmetricClosure
