module
import all Erdos556External.WeightedFanReturn
import all Erdos556External.WeightedWindowReserve
import all Erdos556External.PathCycleUsedDomain

/-! Private #556, Christian Hissibini. Actual weighted-window producer.
The four B anchors, their order, the U completion and the local cost
are proved before the path is recruited. Terminal admissibility remains
three contacts. No reserve/path/pool/matching/return/failure is supplied. -/
namespace Erdos556External.WeightedWindowRecruitment
open Erdos556 DistinctRepresentatives FanPathReturns
set_option autoImplicit false

theorem recruit_weighted_fan_class {N m g b0 b n L u D : Nat}
    (six : 6≤m) (fourteen : 14≤u) (pathLower : m+2≤u) (pathUpper : u≤2*m+1)
    (threshold : max (2*u-1) (2*m+u/2)≤L-(n+5-b))
    (window : D<u) (short : u≤2*D) (room : n+5≤2*b) (four : 4≤b0)
    (witnessRoom : n+8≤g) (length : D+2*(n+6)=2*m+1)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (sides : Bool → List (Fin N)) (distinct : (sides false++sides true).Nodup)
    (sideLower : ∀ side,L≤(sides side).length)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ side,∀ x∈sides side,∀ j,x≠W j)
    (insidePalette : ∀ side,∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=wanted ∨ colour x y=other)
    (cutPalette : ∀ side,∀ x∈sides side,∀ j,colour x (W j)=wanted ∨ colour x (W j)=other)
    (B : Bool → Fin b0 → Fin N) (U : Bool → Fin b → Fin N)
    (bi : ∀ side,Function.Injective (B side)) (ui : ∀ side,Function.Injective (U side))
    (bInside : ∀ side i,B side i∈sides side) (uInside : ∀ side i,U side i∈sides side)
    (bDefects : ∀ side i,(missing colour wanted W (B side i)).length≤1)
    (uDefects : ∀ side i,(missing colour wanted W (U side i)).length≤3) :
    ∃ anchors : Bool → Fin (u-D) → Fin N,
      (∀ side,Function.Injective (anchors side)) ∧
      (∀ i j,anchors false i≠anchors true j) ∧
      (∀ side i,anchors side i∈sides side) ∧
      (∀ side i,(contacts colour wanted W (anchors side i)).length≤2) ∧
      (∀ side i,(missing colour other W (anchors side i)).length≤2) := by
  classical
  have eachDistinct : ∀ side,(sides side).Nodup := by
    intro side
    cases side
    · exact (List.nodup_append.mp distinct).1
    · exact (List.nodup_append.mp distinct).2.1
  have sidesApart : ∀ side,∀ x∈sides side,∀ y∈sides (!side),x≠y := by
    intro side x hx y hy equal
    cases side
    · exact (List.nodup_append.mp distinct).2.2 x hx y hy equal
    · exact (List.nodup_append.mp distinct).2.2 y hy x hx equal.symm
  have each : ∀ side,∃ anchors : Fin (u-D) → Fin N,Function.Injective anchors ∧
      (∀ i,anchors i∈sides side) ∧
      (∀ i,(contacts colour wanted W (anchors i)).length≤2) ∧
      (∀ i,(missing colour other W (anchors i)).length≤2) := by
    intro side
    obtain ⟨nearby,nearDistinct,nearCost,nearSide,A,ai,aSide,aClass,aSpecial⟩ :=
      WeightedWindowReserve.reserve_four_B side (by omega : 5≤n+5) four room sides distinct B U bi ui bInside uInside
    let free := available (sides side) nearby
    have freeDistinct : free.Nodup := (eachDistinct side).filter _
    have budget : (sides side).length≤free.length+nearby.length := available_budget _ _ (eachDistinct side)
    have freeLower : L-(n+5-b)≤free.length := by have bound := sideLower side;omega
    have palette : ∀ x∈free,∀ y∈free,x≠y → colour x y=wanted ∨ colour x y=other := by
      intro x hx y hy ne
      exact insidePalette side x ((mem_available x _ _).mp hx).1 y ((mem_available y _ _).mp hy).1 ne
    obtain ⟨p,pInside⟩ := PathCycleUsedDomain.path_on_actual_list six fourteen pathLower pathUpper free freeDistinct
      (Nat.le_trans threshold freeLower) colour symmetric wanted other palette cycleFree
    have pSide : ∀ i,p.vertex i∈sides side := fun i => ((mem_available _ _ _).mp (pInside i)).1
    have pW : ∀ i j,p.vertex i≠W j := fun i j => outside side _ (pSide i) j
    have aW : ∀ i j,W i≠A j := by
      intro i j
      rcases aSide j with opp | near
      · exact Ne.symm (outside (!side) _ opp i)
      · exact Ne.symm (outside side _ (nearSide near) i)
    have pA : ∀ i j,p.vertex i≠A j := by
      intro i j equal
      rcases aSide j with opp | near
      · exact sidesApart side _ (pSide i) _ opp equal
      · exact ((mem_available _ _ _).mp (pInside i)).2 (equal.symm ▸ near)
    have aDefects : ∀ i,(missing colour wanted W (A i)).length≤3 := by
      intro i
      rcases aClass i with ⟨j,equal⟩ | ⟨s,j,equal⟩
      · rw [equal]
        exact Nat.le_trans (bDefects (!side) j) (by omega)
      · rw [equal]
        exact uDefects s j
    have aSpecialDefects : ∀ i,i.val≤2 ∨ i.val=n+4 → (missing colour wanted W (A i)).length≤1 := by
      intro i special
      have key : i.val<3 ∨ i.val+1=n+5 := by
        rcases special with first | last
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      obtain ⟨j,equal⟩ := aSpecial i key
      rw [equal]
      exact bDefects (!side) j
    let good := fun x => 3≤(contacts colour wanted W x).length
    have failed : ∀ i : Fin (u-D),¬(good (p.vertex (OddWindows.left i)) ∧ good (p.vertex (OddWindows.right i))) := by
      intro i both
      let inside := p.window (D:=D) i
      have edges := p.window_ends (D:=D) i
      apply cycleFree
      apply WeightedFanReturn.cycle_from_weighted_fans colour symmetric wanted inside W A wi ai aW
        (fun j k => pW _ k) (fun j k => pA _ k) aDefects aSpecialDefects
      · change 3≤(contacts colour wanted W ((p.window (D:=D) i).vertex ⟨0,by omega⟩)).length
        rw [edges.1]
        exact both.1
      · change 3≤(contacts colour wanted W ((p.window (D:=D) i).vertex ⟨D,by omega⟩)).length
        rw [edges.2]
        exact both.2
      · exact witnessRoom
      · exact length
    obtain ⟨bad,injective,notGood,_,_,ends,_⟩ := OddWindows.failedWindows_oppositeAnchors p window short good failed
      (fun _ _ => True) (p.vertex ⟨0,by omega⟩) (fun _ _ => True.intro) (fun _ => False) (fun _ h => h)
    have badSide : ∀ i,bad i∈sides side := by
      intro i
      rcases ends i with first | last
      · rw [first];exact pSide _
      · rw [last];exact pSide _
    have contactCap : ∀ i,(contacts colour wanted W (bad i)).length≤2 := by
      intro i
      have absent := notGood i
      change ¬(3≤(contacts colour wanted W (bad i)).length) at absent
      omega
    have defectCap : ∀ i,(missing colour other W (bad i)).length≤2 := by
      intro i
      have subset : missing colour other W (bad i) ⊆ contacts colour wanted W (bad i) := by
        intro j hj
        have absent := (mem_missing colour other W _ j).mp hj
        apply (mem_contacts colour wanted W _ j).mpr
        exact (cutPalette side _ (badSide i) j).resolve_right absent
      have count := (List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter (fun j => decide (colour (bad i) (W j)≠other)))) subset
      exact Nat.le_trans count (contactCap i)
    exact ⟨bad,injective,badSide,contactCap,defectCap⟩
  let anchors := fun side => Classical.choose (each side)
  have spec := fun side => Classical.choose_spec (each side)
  refine ⟨anchors,(fun side => (spec side).1),?_,(fun side => (spec side).2.1),
    (fun side => (spec side).2.2.1),(fun side => (spec side).2.2.2)⟩
  intro i j equal
  exact sidesApart false _ ((spec false).2.1 i) _ ((spec true).2.1 j) equal

#print axioms Erdos556External.WeightedWindowRecruitment.recruit_weighted_fan_class
end Erdos556External.WeightedWindowRecruitment
