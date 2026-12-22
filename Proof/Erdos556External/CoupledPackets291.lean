module
import all Erdos556External.CoupledFullClasses291
import all Erdos556External.TwoSideEvenPaths291
import all Erdos556External.TailSixPathRecruitment

/-! Private R70 actual coupled packet recruitment, Christian Hissibini.
r85: remove the real seed union (at most eight vertices), pack on BOTH
entire real sides with their distinct stock bounds, then select one
colour from the combined list. No equal-size replacement and no supplied
packet family. Necessary consumer of actual four-round families/guards.
-/
namespace Erdos556External.CoupledPackets291
open Erdos556 FanPathReturns ActualFullClasses CoupledWindowRounds291
open DistinctRepresentatives DisjointEvenPaths291
open CoupledRecruitmentProfiles291 (g)
open TailSixPathRecruitment (part preferred)
set_option autoImplicit false

theorem recruit {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (different : wanted≠other)
    (sixWitness : 6≤g m p) (rounds : StageFamilies colour wanted other W supports 3)
    (guards : CoupledReturnProfiles291.PacketGuard m p)
    (banned : List (Fin N)) (banSize : banned.length≤8) :
    ∃ c,(c=other ∨ c=wanted) ∧
      ∃ selected : List (Packet (CoupledReturnProfiles291.halfPath m p) colour
        (part colour other W supports) other wanted (preferred other)),
        selected.length=CoupledReturnProfiles291.commonPackets m p ∧
        (selected.map Packet.vertices).flatten.Nodup ∧
        (∀ packet∈selected,packet.shade=c) ∧
        ∀ packet∈selected,∀ x∈packet.vertices,x∉banned ∧
          ∃ side,x∈lowContacts colour other W 2 (supports side) ∨
            x∈lowContacts colour wanted W 3 (supports side) := by
  classical
  obtain ⟨stocks,_,_,classApart⟩:=CoupledFullClasses291.from_rounds C different sixWitness rounds
  let H:=CoupledReturnProfiles291.halfPath m p
  let counts:=CoupledReturnProfiles291.packets m p
  let k:=CoupledReturnProfiles291.commonPackets m p
  have positive : 0<k := by
    have forest : CoupledReturnProfiles291.gap m p+11≤2*H*k:=guards.2.2.2.2.2.1
    by_contra absent
    have zero : k=0:=by omega
    rw [zero,Nat.mul_zero] at forest
    omega
  have enoughPackets : 2*k-1≤counts false+counts true := by
    dsimp [k,CoupledReturnProfiles291.commonPackets,counts]
    omega
  let Fs:=fun side=>lowContacts colour other W 2 (supports side)
  let Us:=fun side=>lowContacts colour wanted W 3 (supports side)
  let left:=fun side=>available (Fs side) banned
  let right:=fun side=>available (Us side) banned
  have eachDistinct : ∀ side,(supports side).Nodup := by
    intro side
    cases side
    · exact (List.nodup_append.mp C.distinct).1
    · exact (List.nodup_append.mp C.distinct).2.1
  have fData : ∀ side,∀ x∈Fs side,x∈supports side := by
    intro side x hx
    exact ((mem_lowContacts colour other W 2 (supports side) x).mp hx).1
  have uData : ∀ side,∀ x∈Us side,x∈supports side := by
    intro side x hx
    exact ((mem_lowContacts colour wanted W 3 (supports side) x).mp hx).1
  have fND : ∀ side,(Fs side).Nodup:=fun side=>(eachDistinct side).filter _
  have uND : ∀ side,(Us side).Nodup:=fun side=>(eachDistinct side).filter _
  have lData : ∀ side,∀ x∈left side,x∈Fs side ∧ x∉banned:=fun side x hx=>(mem_available x (Fs side) banned).mp hx
  have rData : ∀ side,∀ x∈right side,x∈Us side ∧ x∉banned:=fun side x hx=>(mem_available x (Us side) banned).mp hx
  have nd : ∀ side,(left side++right side).Nodup := by
    intro side
    exact List.nodup_append.mpr ⟨(fND side).filter _,(uND side).filter _,
      fun x hx y hy=>classApart side side x (lData side x hx).1 y (rData side y hy).1⟩
  have cleanInside : ∀ side,∀ x∈left side++right side,x∈supports side := by
    intro side x hx
    rcases List.mem_append.mp hx with hf|hu
    · exact fData side x (lData side x hf).1
    · exact uData side x (rData side x hu).1
  have apart : ∀ x∈left false++right false,∀ y∈left true++right true,x≠y := by
    intro x hx y hy
    exact (List.nodup_append.mp C.distinct).2.2 x (cleanInside false x hx) y (cleanInside true y hy)
  have leftPart : ∀ side,∀ x∈left side,part colour other W supports x=true := by
    intro side x hx
    have member:=(lData side x hx).1
    have full : x∈Fs false++Fs true:=by cases side <;> simp_all
    simpa [part,Fs] using full
  have rightPart : ∀ side,∀ x∈right side,part colour other W supports x=false := by
    intro side x hx
    have member:=(rData side x hx).1
    have absent : x∉Fs false++Fs true := by
      intro inside
      rcases List.mem_append.mp inside with inFalse|inTrue
      · exact classApart false side x inFalse x member rfl
      · exact classApart true side x inTrue x member rfl
    simpa [part,Fs] using absent
  have palette : ∀ side,∀ x∈left side,∀ y∈right side,colour x y=other ∨ colour x y=wanted := by
    intro side x hx y hy
    have ne:=classApart side side x (lData side x hx).1 y (rData side y hy).1
    exact (C.insidePalette side x (fData side x (lData side x hx).1) y (uData side y (rData side y hy).1) ne).symm
  have numericStock : ∀ side,(H+1)*counts side+3*H+8≤CoupledReturnProfiles291.margin m p side := by
    intro side
    have base : 3*H+8≤CoupledReturnProfiles291.margin m p side:=(guards.2.1 side).2.2
    have division:=Nat.div_mul_le_self (CoupledReturnProfiles291.margin m p side-3*H-8) (H+1)
    change (H+1)*((CoupledReturnProfiles291.margin m p side-3*H-8)/(H+1))+3*H+8≤_
    rw [Nat.mul_comm (H+1)]
    omega
  have lEnough : ∀ side,(H+1)*counts side+3*H≤(left side).length := by
    intro side
    have stock:=(stocks side).1
    have loss:=available_budget (Fs side) banned (fND side)
    change (Fs side).length≤(left side).length+banned.length at loss
    have bound:=numericStock side
    change CoupledReturnProfiles291.margin m p side≤(Fs side).length at stock
    omega
  have rEnough : ∀ side,(H+1)*counts side+3*H≤(right side).length := by
    intro side
    have stock:=(stocks side).2
    have loss:=available_budget (Us side) banned (uND side)
    change (Us side).length≤(right side).length+banned.length at loss
    have bound:=numericStock side
    change CoupledReturnProfiles291.margin m p side≤(Us side).length at stock
    omega
  obtain ⟨c,choice,selected,count,distinct,same,inside⟩:=TwoSideEvenPaths291.recruit H colour C.symmetric
    (part colour other W supports) other wanted (Ne.symm different) (preferred other)
    k positive counts enoughPackets left right nd apart leftPart rightPart palette lEnough rEnough
  refine ⟨c,choice,selected,count,distinct,same,?_⟩
  intro packet hp x hx
  rcases List.mem_append.mp (inside packet hp hx) with before|inUTrue
  · rcases List.mem_append.mp before with inFalse|inFTrue
    · rcases List.mem_append.mp inFalse with inFFalse|inUFalse
      · exact ⟨(lData false x inFFalse).2,false,Or.inl (lData false x inFFalse).1⟩
      · exact ⟨(rData false x inUFalse).2,false,Or.inr (rData false x inUFalse).1⟩
    · exact ⟨(lData true x inFTrue).2,true,Or.inl (lData true x inFTrue).1⟩
  · exact ⟨(rData true x inUTrue).2,true,Or.inr (rData true x inUTrue).1⟩

#print axioms recruit
end Erdos556External.CoupledPackets291
