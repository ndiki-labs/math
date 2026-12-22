module
import all C12MinimalExterior
import all C12ExteriorCounting
import all C12ReservedEarContact
import all C12DenseCliqueAttachment

/-! Christian Hissibini, private. The large clique exclusion on the
minimal graph. The exterior edge is forced by the actual minimum
degree and the size of the reserved interior. -/
namespace Erdos556External.C12LargeCliqueExclusion

open RamseyC12 C12ExteriorGeodesic C12ExteriorEar C12CliqueEar
open SimpleGraph
set_option autoImplicit false

private theorem numeric_bound :
    ∀ n : Fin 46,36≤n.val → ∀ r : Fin 11,8≤r.val →
      n.val-r.val<3*(step n.val+2)-1+connectivityFloor n.val := by decide +kernel

private theorem room_for_label {r : Nat} (large : 8≤r)
    (reserved : Set (Fin r)) (two : reserved.ncard≤2) : ∃ a,a∉reserved := by
  classical
  by_contra! all
  have full : reserved=Set.univ := Set.eq_univ_of_forall all
  rw [full,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at two
  omega

theorem excludes_large_clique (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (r : Fin 11) (order : 8≤r.val) (f : Fin r.val→Fin n.val)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true) : False := by
  classical
  let shortEar := ∃ k : Nat,∃ kp : 2≤k,∃ B : Ear G f k (by omega),k+1≤12-r.val
  have bound := numeric_bound n large r order
  have rank : r.val≤10 := by have h:=r.isLt;omega
  have minDegree := C12DenseCliqueAttachment.min_degree G minimal large
  by_cases existsEar : shortEar
  · obtain ⟨k,kp,B,short⟩ := existsEar
    let I := Set.range B.interior
    let reserved : Set (Fin r.val) := {B.start,B.finish}
    have upper : k≤3 := by omega
    have countI : I.ncard=k := by
      rw [show I=Set.range B.interior by rfl,Set.ncard_range_of_injective B.distinct,
        Nat.card_eq_fintype_card,Fintype.card_fin]
    have size : I.ncard≤3 := by omega
    have capacity : I.ncard+r.val≤11 := by omega
    have reserveSize : reserved.ncard≤2 := by
      rw [show reserved={B.start,B.finish} by rfl,Set.ncard_pair B.different]
    have clean (a : Fin r.val) : f a∉I := by
      rintro ⟨j,eq⟩
      exact B.outside j a eq
    have startReserved : B.start∈reserved := by simp [reserved]
    have finishReserved : B.finish∈reserved := by simp [reserved]
    have reserveEdge (_ : (I∪f '' reserved).ncard=5) :
        ∃ x∈I∪f '' reserved,∃ y∈I∪f '' reserved,G.adj x y=true :=
      ⟨f B.start,Or.inr ⟨_,startReserved,rfl⟩,f B.finish,Or.inr ⟨_,finishReserved,rfl⟩,
        clique _ _ B.different⟩
    obtain ⟨C⟩ := C12MinimalExterior.minimum_connection_from_edge G minimal large (by omega)
      (by omega) f once I reserved size reserveSize clean (room_for_label order _ reserveSize) reserveEdge
      (C12DenseCliqueAttachment.exterior_edge G minimal large (by omega) (by omega) f once clique avoid I size capacity)
    have hidden (j : Fin k) : B.interior j∈I := ⟨j,rfl⟩
    have block := no_short_ear_away_from_reserved once clique avoid order kp B short
      (removed := I∪Set.range f) (fun j=>Or.inl (hidden j)) startReserved finishReserved
    have long := connection_length once clique avoid order rank C (fun j=>Or.inr ⟨j,rfl⟩) block
    have noLoss (j : Fin 3) (early : j≠2) (z : Fin n.val) (hz : z∈I) :
        ¬(physicalGraph G).Adj (C.walk.getVert (2+3*j.val)).val z := by
      rintro edge
      obtain ⟨u,rfl⟩ := hz
      have jBound := j.isLt
      have center : 2+3*j.val=2 ∨ 2+3*j.val=5 ∨ 2+3*j.val=8 := by omega
      have fact := C12ReservedEarContact.only_middle_neighbor once clique avoid order kp upper B
        hidden clean startReserved finishReserved C long (2+3*j.val) center u edge
      exact early (Fin.ext (by omega))
    have lastLoss (x : Fin n.val) (hx : x∈I) (y : Fin n.val) (hy : y∈I)
        (left : (physicalGraph G).Adj (C.walk.getVert 8).val x)
        (right : (physicalGraph G).Adj (C.walk.getVert 8).val y) : x=y := by
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      have one := C12ReservedEarContact.only_middle_neighbor once clique avoid order kp upper B
        hidden clean startReserved finishReserved C long 8 (Or.inr (Or.inr rfl)) u left
      have two := C12ReservedEarContact.only_middle_neighbor once clique avoid order kp upper B
        hidden clean startReserved finishReserved C long 8 (Or.inr (Or.inr rfl)) v right
      exact congrArg B.interior (Fin.ext (one.2.2.trans two.2.2.symm))
    have impossible := C12ExteriorCounting.count G minimal large (by omega) (by omega)
      f once minDegree I clean reserved C long noLoss lastLoss
    omega
  let I : Set (Fin n.val) := ∅
  let reserved : Set (Fin r.val) := ∅
  have size : I.ncard≤3 := by simp [I]
  have reserveSize : reserved.ncard≤2 := by simp [reserved]
  have clean : ∀ a,f a∉I := fun a=>by simp [I]
  obtain ⟨C⟩ := C12MinimalExterior.minimum_connection_from_edge G minimal large (by omega)
    (by omega) f once I reserved size reserveSize clean (room_for_label order _ reserveSize)
    (by simp [I,reserved]) (C12DenseCliqueAttachment.exterior_edge G minimal large (by omega) (by omega) f once clique avoid I size (by simp [I]))
  have long := connection_length once clique avoid order rank C (fun j=>Or.inr ⟨j,rfl⟩)
    (fun k kp E low high _ _ => existsEar ⟨k,by omega,E,high⟩)
  have noLoss (j : Fin 3) (_ : j≠2) (z : Fin n.val) (hz : z∈I) :
      ¬(physicalGraph G).Adj (C.walk.getVert (2+3*j.val)).val z := by simp [I] at hz
  have lastLoss (x : Fin n.val) (hx : x∈I) (y : Fin n.val) (_ : y∈I)
      (_ : (physicalGraph G).Adj (C.walk.getVert 8).val x)
      (_ : (physicalGraph G).Adj (C.walk.getVert 8).val y) : x=y := by simp [I] at hx
  have impossible := C12ExteriorCounting.count G minimal large (by omega) (by omega)
    f once minDegree I clean reserved C long noLoss lastLoss
  omega

set_option pp.fullNames true in
#check @excludes_large_clique
#print axioms excludes_large_clique

end Erdos556External.C12LargeCliqueExclusion
