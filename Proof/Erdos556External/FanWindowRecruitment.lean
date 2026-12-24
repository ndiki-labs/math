module
import all Erdos556External.FanPathReturns
import all Erdos556External.PathCycleUsedDomain
import all Erdos556External.TailWindowReserve

/-! Private #556, Christian Hissibini. Shared graph construction for the
next red/green source windows. Actual singleton reserves, their local
cost, the long path and its bad endpoints are recruited in this proof.
The numerical hypotheses are consumed by source-specific callers; this
support alone is not a completed source window or a progress unit. -/
namespace Erdos556External.FanWindowRecruitment
open Erdos556 DistinctRepresentatives FanPathReturns
set_option autoImplicit false

theorem recruit_fan_class {N m g b t h L u D : Nat}
    (six : 6≤m) (fourteen : 14≤u) (pathLower : m+2≤u) (pathUpper : u≤2*m+1)
    (threshold : max (2*u-1) (2*m+u/2)≤L-(t+1-b))
    (window : D<u) (short : u≤2*D) (room : t+1≤2*b)
    (witnessRoom : t+2+2*h≤g) (length : D+2*(t+2)=2*m+1)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (sides : Bool → List (Fin N)) (distinct : (sides false++sides true).Nodup)
    (sideLower : ∀ side,L≤(sides side).length)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ side,∀ x∈sides side,∀ j,x≠W j)
    (insidePalette : ∀ side,∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=wanted ∨ colour x y=other)
    (cutPalette : ∀ side,∀ x∈sides side,∀ j,colour x (W j)=wanted ∨ colour x (W j)=other)
    (family : Bool → Fin b → Fin N) (fi : ∀ side,Function.Injective (family side))
    (fInside : ∀ side i,family side i∈sides side)
    (defects : ∀ side i,(missing colour wanted W (family side i)).length≤h) :
    ∃ anchors : Bool → Fin (u-D) → Fin N,
      (∀ side,Function.Injective (anchors side)) ∧
      (∀ i j,anchors false i≠anchors true j) ∧
      (∀ side i,anchors side i∈sides side) ∧
      (∀ side i,(contacts colour wanted W (anchors side i)).length≤h+1) ∧
      (∀ side i,(missing colour other W (anchors side i)).length≤h+1) := by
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
  have each : ∀ side,∃ A : Fin (u-D) → Fin N,Function.Injective A ∧
      (∀ i,A i∈sides side) ∧
      (∀ i,(contacts colour wanted W (A i)).length≤h+1) ∧
      (∀ i,(missing colour other W (A i)).length≤h+1) := by
    intro side
    obtain ⟨opposite,nearby,nd,oppLen,nearLen,total,oppIn,nearIn⟩ :=
      TailWindowReserve.two_sided_singletons side family fi
        (fun side i j => sidesApart side _ (fInside side i) _ (fInside (!side) j)) room
    let all := opposite++nearby
    let A := fun i : Fin (t+1) => all[i.val]'(by change i.val<(opposite++nearby).length;rw [total];exact i.isLt)
    have ai : Function.Injective A := by
      intro i j same
      exact Fin.ext (nd.eq_of_getElem_eq (by rw [total];exact i.isLt) (by rw [total];exact j.isLt) same)
    have aMember : ∀ i,A i∈all := fun _ => List.getElem_mem _
    have aClass : ∀ i,(∃ j,A i=family (!side) j) ∨ A i∈nearby := by
      intro i
      rcases List.mem_append.mp (aMember i) with left | right
      · exact Or.inl (oppIn _ left)
      · exact Or.inr right
    have aSide : ∀ i,∃ side,A i∈sides side := by
      intro i
      rcases aClass i with ⟨j,equal⟩ | member
      · exact ⟨!side,equal.symm ▸ fInside (!side) j⟩
      · obtain ⟨j,equal⟩ := nearIn _ member
        exact ⟨side,equal.symm ▸ fInside side j⟩
    have aDefects : ∀ i,(missing colour wanted W (A i)).length≤h := by
      intro i
      rcases aClass i with ⟨j,equal⟩ | member
      · rw [equal];exact defects (!side) j
      · obtain ⟨j,equal⟩ := nearIn _ member
        rw [equal];exact defects side j
    let free := available (sides side) nearby
    have freeDistinct : free.Nodup := (eachDistinct side).filter _
    have budget : (sides side).length≤free.length+nearby.length := available_budget _ _ (eachDistinct side)
    have freeLower : L-(t+1-b)≤free.length := by
      have bound := sideLower side
      omega
    have palette : ∀ x∈free,∀ y∈free,x≠y → colour x y=wanted ∨ colour x y=other := by
      intro x hx y hy ne
      exact insidePalette side x ((mem_available x _ _).mp hx).1 y ((mem_available y _ _).mp hy).1 ne
    obtain ⟨p,pInside⟩ := PathCycleUsedDomain.path_on_actual_list six fourteen pathLower pathUpper
      free freeDistinct (Nat.le_trans threshold freeLower) colour symmetric wanted other palette cycleFree
    have pSide : ∀ j,p.vertex j∈sides side := fun j => ((mem_available _ _ _).mp (pInside j)).1
    have pW : ∀ i j,p.vertex i≠W j := fun i j => outside side _ (pSide i) j
    have aW : ∀ i j,W i≠A j := by
      intro i j
      obtain ⟨s,member⟩ := aSide j
      exact Ne.symm (outside s _ member i)
    have pA : ∀ i j,p.vertex i≠A j := by
      intro i j equal
      rcases aClass j with ⟨k,same⟩ | member
      · exact sidesApart side _ (pSide i) _ (fInside (!side) k) (equal.trans same)
      · exact ((mem_available _ _ _).mp (pInside i)).2 (equal.symm ▸ member)
    let good := fun x => h+2≤(contacts colour wanted W x).length
    have failed : ∀ i : Fin (u-D),¬(good (p.vertex (OddWindows.left i)) ∧ good (p.vertex (OddWindows.right i))) := by
      intro i both
      let inside := p.window (D:=D) i
      have edges := p.window_ends (D:=D) i
      apply cycleFree
      apply cycle_from_fan_bounds colour symmetric wanted inside W A wi ai aW
        (fun j k => pW _ k) (fun j k => pA _ k) aDefects
      · change h+2≤(contacts colour wanted W ((p.window (D:=D) i).vertex ⟨0,by omega⟩)).length
        rw [edges.1]
        exact both.1
      · change h+2≤(contacts colour wanted W ((p.window (D:=D) i).vertex ⟨D,by omega⟩)).length
        rw [edges.2]
        exact both.2
      · exact witnessRoom
      · exact length
    obtain ⟨bad,injective,notGood,_,_,ends,_⟩ := OddWindows.failedWindows_oppositeAnchors p window short good
      failed (fun _ _ => True) (p.vertex ⟨0,by omega⟩) (fun _ _ => True.intro)
      (fun _ => False) (fun _ h => h)
    have badSide : ∀ i,bad i∈sides side := by
      intro i
      rcases ends i with first | last
      · rw [first];exact pSide _
      · rw [last];exact pSide _
    have contactCap : ∀ i,(contacts colour wanted W (bad i)).length≤h+1 := by
      intro i
      have absent := notGood i
      change ¬(h+2≤(contacts colour wanted W (bad i)).length) at absent
      omega
    have defectCap : ∀ i,(missing colour other W (bad i)).length≤h+1 := by
      intro i
      have subset : missing colour other W (bad i) ⊆ contacts colour wanted W (bad i) := by
        intro j hj
        have absent := (mem_missing colour other W (bad i) j).mp hj
        apply (mem_contacts colour wanted W (bad i) j).mpr
        exact (cutPalette side _ (badSide i) j).resolve_right absent
      have count := (List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter (fun j => decide (colour (bad i) (W j)≠other)))) subset
      exact Nat.le_trans count (contactCap i)
    exact ⟨bad,injective,badSide,contactCap,defectCap⟩
  let anchors := fun side => Classical.choose (each side)
  have spec := fun side => Classical.choose_spec (each side)
  refine ⟨anchors,(fun side => (spec side).1),?_,
    (fun side => (spec side).2.1),(fun side => (spec side).2.2.1),(fun side => (spec side).2.2.2)⟩
  intro i j equal
  exact sidesApart false _ ((spec false).2.1 i) _ ((spec true).2.1 j) equal

#print axioms Erdos556External.FanWindowRecruitment.recruit_fan_class
end Erdos556External.FanWindowRecruitment
