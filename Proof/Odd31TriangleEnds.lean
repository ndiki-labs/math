module
import all Odd31EndpointSixty
import all Odd33TightContacts
import all Odd32TrimmedContacts
import all Odd31CycleJoins
import all Erdos556External.BicycleCyclePair
import all Erdos556External.ActualCoreComponents

namespace Erdos556External.Odd31TriangleEnds
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension PathDoubleSweep BicycleCyclePair CommonNeighborExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem missing_only {V : Type} [Fintype V] (G : SimpleGraph V)
    (D : Set V) (c : V) (single : D = {c}) (x : ↥(Dᶜ)) (missing : ¬G.Adj x.val c) :
    degree G.Adj x.val ≤ degree (G.induce Dᶜ).Adj x := by
  have member (w : V) (h : w ∈ D) : w=c := by simpa only [single,Set.mem_singleton_iff] using h
  let lift (v : {w // G.Adj x.val w}) :
      {w : ↥(Dᶜ) // (G.induce Dᶜ).Adj x w} :=
    ⟨⟨v.val, by
      change v.val ∉ D
      intro included
      exact missing (member v.val included ▸ v.property)⟩, v.property⟩
  apply Fintype.card_le_of_injective lift
  intro a b same
  exact Subtype.ext (congrArg (fun w => w.val.val) same)

theorem unique_low {V : Type} [Fintype V] (G : SimpleGraph V) {p : Nat}
    (T : OddBase G 1) (B : Bicycle T p) (rangeLo : 59≤p) (rangeHi : p≤60)
    (minimum : ∀ v, 40≤degree G.Adj v) (maximal : Maximal B)
    (noCycle : ¬(labelled G).HasCycleLength 63)
    (z x y : Outside B.standardDeleted)
    (xz : (G.induce T.deletedᶜ).Adj x.val z.val)
    (zy : (G.induce T.deletedᶜ).Adj z.val y.val)
    (lowX : outsideContacts B.standardDeleted x.val < 24)
    (lowY : outsideContacts B.standardDeleted y.val < 24) : x=y := by
  classical
  have absent := B.nonextendible maximal
  by_contra different
  let D := T.deleted
  let H := G.induce Dᶜ
  let c := T.path.vertex (2 : Fin 3)
  let P := B.standardDeleted
  let a := B.standard.vertex 0
  let b := B.standard.vertex (Fin.last p)
  have single : D = {c} := by
    ext v
    change (∃ j : Fin 3, (j.val≠0 ∧ j.val≠1) ∧ T.path.vertex j=v) ↔ v=c
    constructor
    · rintro ⟨j,h,rfl⟩
      have index : j = (2 : Fin 3) := by apply Fin.ext; have := j.isLt; simpa using (show j.val=2 by omega)
      exact congrArg T.path.vertex index
    · rintro rfl
      exact ⟨2,by decide,rfl⟩
  have cIn : c ∈ D := single.symm ▸ Set.mem_singleton c
  have dc : D.ncard=1 := by rw [single, Set.ncard_singleton]
  have retained (v : ↥(Dᶜ)) : 39≤degree H.Adj v := by
    have old := minimum v.val
    have lost := degree_after_deletion G D v
    change degree G.Adj v.val ≤ degree H.Adj v + D.ncard at lost
    omega
  have cX : 16≤contacts P x.val := by
    have split := degree_split P x.val
    change degree H.Adj x.val = contacts P x.val + outsideContacts P x.val at split
    have deg := retained x.val
    change outsideContacts P x.val < 24 at lowX
    omega
  have cY : 16≤contacts P y.val := by
    have split := degree_split P y.val
    change degree H.Adj y.val = contacts P y.val + outsideContacts P y.val at split
    have deg := retained y.val
    change outsideContacts P y.val < 24 at lowY
    omega
  have ne : x.val ≠ y.val := fun eq => different (Subtype.ext eq)
  have sweep : 2*(contacts P x.val+contacts P y.val) < p+6 := by
    by_contra! enough
    exact absent (extend_through_common (fun _ _ e => e.symm) (fun _ h => H.irrefl h)
      P x.val y.val z.val ne x.property y.property z.property xz zy enough)
  have adjC (v : ↥(Dᶜ)) (n : contacts P v=16) (low : outsideContacts P v<24) :
      G.Adj v.val c := by
    by_contra missing
    have lifts := missing_only G D c single v missing
    have deg := minimum v.val
    have split := degree_split P v
    change degree H.Adj v = contacts P v + outsideContacts P v at split
    change degree G.Adj v.val ≤ degree H.Adj v at lifts
    omega
  have ca : G.Adj c a := by
    change G.Adj c (B.standard.vertex ⟨0,by omega⟩)
    rw [B.first]
    exact T.close
  have bc : G.Adj b c := by
    change G.Adj (B.standard.vertex ⟨p,by omega⟩) c
    rw [B.last]
    exact T.path.step (1 : Fin 2)
  have xy : x.val.val ≠ y.val.val := fun eq => ne (Subtype.ext eq)
  have xC : x.val.val ≠ c := fun eq => x.val.property (eq.symm ▸ cIn)
  have yC : y.val.val ≠ c := fun eq => y.val.property (eq.symm ▸ cIn)
  have avoidX (j) : B.standard.vertex j ≠ x.val.val := fun eq => x.property j (Subtype.ext eq)
  have avoidY (j) : B.standard.vertex j ≠ y.val.val := fun eq => y.property j (Subtype.ext eq)
  have avoidC (j) : B.standard.vertex j ≠ c := fun eq => (P.vertex j).property (show B.standard.vertex j ∈ D from eq.symm ▸ cIn)
  have differentEnds : b ≠ a := fun eq => by
    have number := congrArg Fin.val (B.standard.injective eq)
    change p=0 at number
    omega
  let X := x.val.val
  let Y := y.val.val
  let Z := z.val.val
  have xZ : X≠Z := G.ne_of_adj xz
  have zY : Z≠Y := G.ne_of_adj zy
  have zC : Z≠c := fun eq => z.val.property (show Z∈D from eq.symm ▸ cIn)
  change X≠Y at xy
  change X≠c at xC
  change Y≠c at yC
  have avoidZ (j) : B.standard.vertex j ≠ Z := fun eq => z.property j (Subtype.ext eq)
  have fresh4 (v : V) (mem : v=X ∨ v=Y ∨ v=Z ∨ v=c) (k) : B.standard.vertex k≠v := by
    rcases mem with rfl|rfl|rfl|rfl
    · exact avoidX k
    · exact avoidY k
    · exact avoidZ k
    · exact avoidC k
  have closeBase : G.Adj b a := by
    change G.Adj (B.standard.vertex ⟨p,by omega⟩) (B.standard.vertex ⟨0,by omega⟩)
    rw [B.first,B.last]
    exact (T.path.step (0 : Fin 2)).symm
  have budgetXY := Odd33TightContacts.budget (fun _ _ e => e.symm) (fun _ e=>H.irrefl e)
    P x.val y.val z.val ne x.property y.property z.property xz zy (by omega) absent
  change 2*(contacts P x.val+contacts P y.val)
    + (if G.Adj Y a then 0 else 1) + (if G.Adj X b then 0 else 1) ≤ p+5 at budgetXY
  by_cases p59 : p=59
  · have up : G.Adj Y a := by
      by_contra miss
      simp only [ite_eq_right miss] at budgetXY
      omega
    have down : G.Adj X b := by
      by_contra miss
      simp only [ite_eq_right miss] at budgetXY
      omega
    apply noCycle
    apply Odd31CycleJoins.slice_list G B.standard 0 (Fin.last p) (by simp [p59,Fin.last])
      [X,Z,Y] (by simp [p59,Fin.last])
    · simp [List.nodup_cons,xZ,xy,zY]
    · intro v mem k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact fresh4 v (by tauto) k
    exact .cons down.symm (.cons xz (.cons zy (.cons up (.single _))))
  have p60 : p=60 := by omega
  subst p
  have xc : G.Adj X c := adjC x.val (by omega) lowX
  have yc : G.Adj Y c := adjC y.val (by omega) lowY
  have supportX (xc : G.Adj X c) (i : Fin 61) (e : H.Adj x.val (P.vertex i)) : i.val+2≤60 := by
    have gaps := Odd31EndpointSixty.exclude G B.standard closeBase c X avoidC avoidX ca bc.symm xc noCycle
    by_contra! near
    have bound := i.isLt
    have pair : i=59 ∨ i=60 := by
      by_cases eq : i.val=59
      · exact Or.inl (Fin.ext eq)
      exact Or.inr (Fin.ext (by omega))
    rcases pair with rfl|rfl
    · exact gaps.2.2.1 e
    exact gaps.2.2.2 e
  have supportY (yc : G.Adj Y c) (i : Fin 61) (e : H.Adj y.val (P.vertex i)) : 2≤ i.val := by
    have gaps := Odd31EndpointSixty.exclude G B.standard closeBase c Y avoidC avoidY ca bc.symm yc noCycle
    by_contra! near
    have pair : i=0 ∨ i=1 := by
      by_cases eq : i.val=0
      · exact Or.inl (Fin.ext eq)
      exact Or.inr (Fin.ext (by omega))
    rcases pair with rfl|rfl
    · exact gaps.1 e
    exact gaps.2.1 e
  have cut := (Odd32TrimmedContacts.budget (fun _ _ e=>e.symm) (fun _ e=>H.irrefl e)
    P x.val y.val z.val ne x.property y.property z.property xz zy (by omega) absent
    2 2 (by decide) (by decide) (supportY yc) (supportX xc)).1
  omega

#print axioms unique_low
end Erdos556External.Odd31TriangleEnds
