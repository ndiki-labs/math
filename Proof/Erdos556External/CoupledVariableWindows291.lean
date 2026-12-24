module
import all Erdos556External.FanWindowRecruitment
import all Erdos556External.WeightedWindowRecruitment

/-! Private R68 candidate, Christian Hissibini. Source r85 coupled orders:
unequal real side families, actual opposite-side-first reserves, and
local path costs r-b(!side). No disjointness of B and U is postulated.
The generic real graph spine is selected for CoupledOddBand291, OPEN.
Numeric profile existence, finite coverage and initial families are not
proved by these supports. They are not progress or admission units. -/
namespace Erdos556External.CoupledVariableWindows291
open Erdos556 DistinctRepresentatives FanPathReturns
set_option autoImplicit false

theorem two_sided_singletons {α : Type} {r : Nat} (b : Bool → Nat) (side : Bool)
    (labels : (s : Bool) → Fin (b s) → α) (injective : ∀ side,Function.Injective (labels side))
    (apart : ∀ side i j,labels side i≠labels (!side) j) (room : r≤b false+b true) :
    ∃ opposite nearby : List α,(opposite++nearby).Nodup ∧
      opposite.length=min r (b (!side)) ∧ nearby.length=r-b (!side) ∧ (opposite++nearby).length=r ∧
      (∀ x∈opposite,∃ i,x=labels (!side) i) ∧
      (∀ x∈nearby,∃ i,x=labels side i) := by
  have roomAt : r≤b side+b (!side) := by
    cases side <;> simpa only [Bool.not_false,Bool.not_true,Nat.add_comm] using room
  let bank := fun s => List.ofFn (labels s)
  let opposite := (bank (!side)).take r
  let nearby := (bank side).take (r-b (!side))
  have distinct : ∀ s,(bank s).Nodup := fun s => List.nodup_ofFn.mpr (injective s)
  have member {s : Bool} {x : α} (inside : x∈bank s) : ∃ i,x=labels s i := by
    obtain ⟨i,same⟩ := List.mem_ofFn.mp inside
    exact ⟨i,same.symm⟩
  have oppIn : ∀ x∈opposite,∃ i,x=labels (!side) i := by
    intro x hx
    exact member (List.mem_of_mem_take hx)
  have localIn : ∀ x∈nearby,∃ i,x=labels side i := by
    intro x hx
    exact member (List.mem_of_mem_take hx)
  have nd : (opposite++nearby).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(distinct (!side)).take,(distinct side).take,?_⟩
    intro x hx y hy same
    obtain ⟨i,ei⟩ := localIn y hy
    obtain ⟨j,ej⟩ := oppIn x hx
    exact apart side i j (ei.symm.trans (same.symm.trans ej))
  have oppositeLength : opposite.length=min r (b (!side)) := by simp [opposite,bank]
  have localLength : nearby.length=r-b (!side) := by simp [nearby,bank];omega
  refine ⟨opposite,nearby,nd,oppositeLength,localLength,?_,oppIn,localIn⟩
  simp only [List.length_append,oppositeLength,localLength]
  omega

theorem reserve_four_B {V : Type} {r : Nat} (b0 b : Bool → Nat) (side : Bool)
    (five : 5≤r) (four : ∀ s,4≤b0 s) (room : r≤b false+b true)
    (supports : Bool → List V) (distinct : (supports false++supports true).Nodup)
    (B : (s : Bool) → Fin (b0 s) → V) (U : (s : Bool) → Fin (b s) → V)
    (bi : ∀ side,Function.Injective (B side)) (ui : ∀ side,Function.Injective (U side))
    (bInside : ∀ side i,B side i∈supports side) (uInside : ∀ side i,U side i∈supports side) :
    ∃ nearby : List V,nearby.Nodup ∧ nearby.length≤r-b (!side) ∧ nearby ⊆ supports side ∧
      ∃ A : Fin r → V,Function.Injective A ∧
        (∀ i,A i∈supports (!side) ∨ A i∈nearby) ∧
        (∀ i,(∃ j,A i=B (!side) j) ∨ (∃ s j,A i=U s j)) ∧
        (∀ i,i.val<3 ∨ i.val+1=r → ∃ j,A i=B (!side) j) := by
  classical
  have fourOpp := four (!side)
  have roomAt : r≤b side+b (!side) := by
    cases side <;> simpa only [Bool.not_false,Bool.not_true,Nat.add_comm] using room
  let forced := (List.ofFn (B (!side))).take 4
  have forceDistinct : forced.Nodup := (List.nodup_ofFn.mpr (bi (!side))).take
  have forceLen : forced.length=4 := by simp [forced];omega
  have getMember {k : Nat} (labels : Fin k → V) {x : V} (hx : x∈List.ofFn labels) : ∃ i,x=labels i := by
    obtain ⟨i,same⟩ := List.mem_ofFn.mp hx
    exact ⟨i,same.symm⟩
  have forceIn : ∀ x∈forced,∃ j,x=B (!side) j := by
    intro x hx
    exact getMember _ (List.mem_of_mem_take hx)
  have forceSide : forced ⊆ supports (!side) := by
    intro x hx
    obtain ⟨j,same⟩ := forceIn x hx
    rw [same]
    exact bInside (!side) j
  have sidesApart : ∀ s,∀ x∈supports s,∀ y∈supports (!s),x≠y := by
    intro s x hx y hy equal
    cases s
    · exact (List.nodup_append.mp distinct).2.2 x hx y hy equal
    · exact (List.nodup_append.mp distinct).2.2 y hy x hx equal.symm
  let O := available (List.ofFn (U (!side))) forced
  have oDistinct : O.Nodup := (List.nodup_ofFn.mpr (ui (!side))).filter _
  have oBudget : b (!side)≤O.length+4 := by
    have budget := available_budget (List.ofFn (U (!side))) forced (List.nodup_ofFn.mpr (ui (!side)))
    change (List.ofFn (U (!side))).length≤O.length+forced.length at budget
    simpa only [List.length_ofFn,forceLen] using budget
  let opposite := O.take (r-4)
  let nearby := (List.ofFn (U side)).take ((r-4)-O.length)
  let ordinary := opposite++nearby
  have nearLen : nearby.length=(r-4)-O.length := by
    simp only [nearby,List.length_take,List.length_ofFn]
    omega
  have oppLen : opposite.length=min (r-4) O.length := by simp [opposite]
  have ordinaryLen : ordinary.length=r-4 := by
    simp only [ordinary,List.length_append,oppLen,nearLen]
    omega
  have nearCost : nearby.length≤r-b (!side) := by rw [nearLen];omega
  have nearDistinct : nearby.Nodup := (List.nodup_ofFn.mpr (ui side)).take
  have oppU : ∀ x∈opposite,∃ j,x=U (!side) j := by
    intro x hx
    have member := ((mem_available x _ _).mp (List.mem_of_mem_take hx)).1
    exact getMember _ member
  have nearU : ∀ x∈nearby,∃ j,x=U side j := by
    intro x hx
    exact getMember _ (List.mem_of_mem_take hx)
  have oppSide : opposite ⊆ supports (!side) := by
    intro x hx
    obtain ⟨j,same⟩ := oppU x hx
    rw [same];exact uInside (!side) j
  have nearSide : nearby ⊆ supports side := by
    intro x hx
    obtain ⟨j,same⟩ := nearU x hx
    rw [same];exact uInside side j
  have ordinaryDistinct : ordinary.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨oDistinct.take,nearDistinct,?_⟩
    intro x hx y hy equal
    exact sidesApart side y (nearSide hy) x (oppSide hx) equal.symm
  have baseDistinct : (forced++ordinary).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨forceDistinct,ordinaryDistinct,?_⟩
    intro x hx y hy equal
    rcases List.mem_append.mp hy with oppositeIn | nearIn
    · have away := ((mem_available y _ _).mp (List.mem_of_mem_take oppositeIn)).2
      exact away (equal ▸ hx)
    · exact sidesApart side y (nearSide nearIn) x (forceSide hx) equal.symm
  let front := forced.take 3
  let suffix := forced.drop 3
  let ordered := (front++ordinary)++suffix
  have prefLen : front.length=3 := by simp [front,forceLen]
  have suffixLen : suffix.length=1 := by simp [suffix,forceLen]
  have join : front++suffix=forced := List.take_append_drop 3 forced
  have comm : (ordinary++suffix).Perm (suffix++ordinary) := List.perm_append_comm
  have perm0 := List.Perm.append_left front comm
  have rhs : front++(suffix++ordinary)=forced++ordinary := by rw [←List.append_assoc,join]
  rw [rhs] at perm0
  have perm : ordered.Perm (forced++ordinary) := by simpa only [ordered,List.append_assoc] using perm0
  have orderedDistinct : ordered.Nodup := perm.nodup_iff.mpr baseDistinct
  have orderedLen : ordered.length=r := by
    simp only [ordered,List.length_append,prefLen,ordinaryLen,suffixLen]
    omega
  let A := fun i : Fin r => ordered[i.val]'(by rw [orderedLen];exact i.isLt)
  have ai : Function.Injective A := by
    intro i j same
    exact Fin.ext (orderedDistinct.eq_of_getElem_eq (by rw [orderedLen];exact i.isLt) (by rw [orderedLen];exact j.isLt) same)
  have aMember : ∀ i,A i∈forced++ordinary := fun i => perm.mem_iff.mp (List.getElem_mem _)
  refine ⟨nearby,nearDistinct,nearCost,nearSide,A,ai,?_,?_,?_⟩
  · intro i
    rcases List.mem_append.mp (aMember i) with f | o
    · exact Or.inl (forceSide f)
    · rcases List.mem_append.mp o with opp | near
      · exact Or.inl (oppSide opp)
      · exact Or.inr near
  · intro i
    rcases List.mem_append.mp (aMember i) with f | o
    · exact Or.inl (forceIn _ f)
    · rcases List.mem_append.mp o with opp | near
      · obtain ⟨j,same⟩ := oppU _ opp
        exact Or.inr ⟨!side,j,same⟩
      · obtain ⟨j,same⟩ := nearU _ near
        exact Or.inr ⟨side,j,same⟩
  · intro i special
    have inForce : A i∈forced := by
      rcases special with early | last
      · have firstBound : i.val<(front++ordinary).length := by simp only [List.length_append,prefLen];omega
        have prefBound : i.val<front.length := by rw [prefLen];omega
        have value : A i=front[i.val]'prefBound := by
          change ((front++ordinary)++suffix)[i.val]'(by change i.val<ordered.length;rw [orderedLen];exact i.isLt)=_
          rw [List.getElem_append_left firstBound,List.getElem_append_left prefBound]
        rw [value]
        exact List.mem_of_mem_take (List.getElem_mem _)
      · have after : (front++ordinary).length≤i.val := by
          simp only [List.length_append,prefLen,ordinaryLen]
          omega
        have offset : i.val-(front++ordinary).length=0 := by
          simp only [List.length_append,prefLen,ordinaryLen]
          omega
        have value : A i=suffix[0]'(by rw [suffixLen];omega) := by
          change ((front++ordinary)++suffix)[i.val]'(by change i.val<ordered.length;rw [orderedLen];exact i.isLt)=_
          rw [List.getElem_append_right after]
          simp only [offset]
        rw [value]
        exact List.mem_of_mem_drop (List.getElem_mem _)
    exact forceIn _ inForce

theorem recruit_fan_class {N m g t h D : Nat} (b L u : Bool → Nat)
    (six : 6≤m) (fourteen : ∀ s,14≤u s) (pathLower : ∀ s,m+2≤u s) (pathUpper : ∀ s,u s≤2*m+1)
    (threshold : ∀ s,max (2*u s-1) (2*m+u s/2)≤L s-(t+1-b (!s)))
    (window : ∀ s,D<u s) (short : ∀ s,u s≤2*D) (room : t+1≤b false+b true)
    (witnessRoom : t+2+2*h≤g) (length : D+2*(t+2)=2*m+1)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (sides : Bool → List (Fin N)) (distinct : (sides false++sides true).Nodup)
    (sideLower : ∀ side,L side≤(sides side).length)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ side,∀ x∈sides side,∀ j,x≠W j)
    (insidePalette : ∀ side,∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=wanted ∨ colour x y=other)
    (cutPalette : ∀ side,∀ x∈sides side,∀ j,colour x (W j)=wanted ∨ colour x (W j)=other)
    (family : (s : Bool) → Fin (b s) → Fin N) (fi : ∀ side,Function.Injective (family side))
    (fInside : ∀ side i,family side i∈sides side)
    (defects : ∀ side i,(missing colour wanted W (family side i)).length≤h) :
    ∃ anchors : (s : Bool) → Fin (u s-D) → Fin N,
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
  have each : ∀ side,∃ A : Fin (u side-D) → Fin N,Function.Injective A ∧
      (∀ i,A i∈sides side) ∧
      (∀ i,(contacts colour wanted W (A i)).length≤h+1) ∧
      (∀ i,(missing colour other W (A i)).length≤h+1) := by
    intro side
    obtain ⟨opposite,nearby,nd,oppLen,nearLen,total,oppIn,nearIn⟩ :=
      two_sided_singletons b side family fi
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
    have freeLower : L side-(t+1-b (!side))≤free.length := by
      have bound := sideLower side
      omega
    have palette : ∀ x∈free,∀ y∈free,x≠y → colour x y=wanted ∨ colour x y=other := by
      intro x hx y hy ne
      exact insidePalette side x ((mem_available x _ _).mp hx).1 y ((mem_available y _ _).mp hy).1 ne
    obtain ⟨p,pInside⟩ := PathCycleUsedDomain.path_on_actual_list six (fourteen side) (pathLower side) (pathUpper side)
      free freeDistinct (Nat.le_trans (threshold side) freeLower) colour symmetric wanted other palette cycleFree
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
    have thisWindow := window side
    have thisShort := short side
    have thisLower := pathLower side
    have failed : ∀ i : Fin (u side-D),¬(good (p.vertex (OddWindows.left i)) ∧ good (p.vertex (OddWindows.right i))) := by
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
    obtain ⟨bad,injective,notGood,_,_,ends,_⟩ := OddWindows.failedWindows_oppositeAnchors p (window side) (short side) good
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

theorem recruit_weighted_fan_class {N m g n D : Nat} (b0 b L u : Bool → Nat)
    (six : 6≤m) (fourteen : ∀ s,14≤u s) (pathLower : ∀ s,m+2≤u s) (pathUpper : ∀ s,u s≤2*m+1)
    (threshold : ∀ s,max (2*u s-1) (2*m+u s/2)≤L s-(n+5-b (!s)))
    (window : ∀ s,D<u s) (short : ∀ s,u s≤2*D) (room : n+5≤b false+b true) (four : ∀ s,4≤b0 s)
    (witnessRoom : n+8≤g) (length : D+2*(n+6)=2*m+1)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (sides : Bool → List (Fin N)) (distinct : (sides false++sides true).Nodup)
    (sideLower : ∀ side,L side≤(sides side).length)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ side,∀ x∈sides side,∀ j,x≠W j)
    (insidePalette : ∀ side,∀ x∈sides side,∀ y∈sides side,x≠y → colour x y=wanted ∨ colour x y=other)
    (cutPalette : ∀ side,∀ x∈sides side,∀ j,colour x (W j)=wanted ∨ colour x (W j)=other)
    (B : (s : Bool) → Fin (b0 s) → Fin N) (U : (s : Bool) → Fin (b s) → Fin N)
    (bi : ∀ side,Function.Injective (B side)) (ui : ∀ side,Function.Injective (U side))
    (bInside : ∀ side i,B side i∈sides side) (uInside : ∀ side i,U side i∈sides side)
    (bDefects : ∀ side i,(missing colour wanted W (B side i)).length≤1)
    (uDefects : ∀ side i,(missing colour wanted W (U side i)).length≤3) :
    ∃ anchors : (s : Bool) → Fin (u s-D) → Fin N,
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
  have each : ∀ side,∃ anchors : Fin (u side-D) → Fin N,Function.Injective anchors ∧
      (∀ i,anchors i∈sides side) ∧
      (∀ i,(contacts colour wanted W (anchors i)).length≤2) ∧
      (∀ i,(missing colour other W (anchors i)).length≤2) := by
    intro side
    obtain ⟨nearby,nearDistinct,nearCost,nearSide,A,ai,aSide,aClass,aSpecial⟩ :=
      reserve_four_B b0 b side (by omega : 5≤n+5) four room sides distinct B U bi ui bInside uInside
    let free := available (sides side) nearby
    have freeDistinct : free.Nodup := (eachDistinct side).filter _
    have budget : (sides side).length≤free.length+nearby.length := available_budget _ _ (eachDistinct side)
    have freeLower : L side-(n+5-b (!side))≤free.length := by have bound := sideLower side;omega
    have palette : ∀ x∈free,∀ y∈free,x≠y → colour x y=wanted ∨ colour x y=other := by
      intro x hx y hy ne
      exact insidePalette side x ((mem_available x _ _).mp hx).1 y ((mem_available y _ _).mp hy).1 ne
    obtain ⟨p,pInside⟩ := PathCycleUsedDomain.path_on_actual_list six (fourteen side) (pathLower side) (pathUpper side) free freeDistinct
      (Nat.le_trans (threshold side) freeLower) colour symmetric wanted other palette cycleFree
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
    have thisWindow := window side
    have thisShort := short side
    have thisLower := pathLower side
    have failed : ∀ i : Fin (u side-D),¬(good (p.vertex (OddWindows.left i)) ∧ good (p.vertex (OddWindows.right i))) := by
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
    obtain ⟨bad,injective,notGood,_,_,ends,_⟩ := OddWindows.failedWindows_oppositeAnchors p (window side) (short side) good failed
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

#check two_sided_singletons
#print axioms two_sided_singletons
#check reserve_four_B
#print axioms reserve_four_B
#check recruit_fan_class
#print axioms recruit_fan_class
#check recruit_weighted_fan_class
#print axioms recruit_weighted_fan_class
end Erdos556External.CoupledVariableWindows291
