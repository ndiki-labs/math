module
import all Erdos556External.TwoPathExtension

/-! Private candidate, Christian Hissibini. Source134/odd137: recruit a
real four-consecutive-vertex window of Q with the contact budget needed
by the six-neighbour fan. The output includes its actual simple path and
all four positions in Q, not just a numerical minimum. -/
namespace Erdos556External.FourBlockSelection
open Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

theorem select {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (symm:∀x y,edge x y → edge y x) (P:Path edge (p+1)) (Q:Path edge (q+1))
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P) (long:7 ≤ q):
    ∃k:Nat,∃room:k+3 ≤ q,∃B:Path edge 4,
      (∀b:Fin 4,B.vertex b=Q.vertex ⟨k+b.val,by have h:=b.isLt;omega⟩) ∧
      (q-2)*(∑b:Fin 4,contacts P (B.vertex b)) ≤ 4*(p+q+1) := by
  classical
  let L:Nat:=(q+1)/4
  have positive:0 < L:=by dsimp [L];omega
  have lower:q-2 ≤ 4*L:=by dsimp [L];omega
  have upper:4*L ≤ q+1:=by dsimp [L];omega
  let block:Fin L → Fin 4 → Fin (q+1):=fun j b=>⟨4*j.val+b.val,by have:=j.isLt;have:=b.isLt;omega⟩
  have blockInj:Function.Injective (fun jb:Fin L×Fin 4=>block jb.1 jb.2) := by
    intro a b same
    have values:=congrArg Fin.val same
    change 4*a.1.val+a.2.val=4*b.1.val+b.2.val at values
    have:=a.2.isLt
    have:=b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let value:Fin L → Nat:=fun j=>∑b:Fin 4,contacts P (Q.vertex (block j b))
  have total:(∑j:Fin L,value j) ≤ p+q+1 := by
    let code:{a:(Fin L×Fin 4)×Fin (p+1)//edge (Q.vertex (block a.1.1 a.1.2)) (P.vertex a.2)} →
        {ij:Fin (p+1)×Fin (q+1)//edge (P.vertex ij.1) (Q.vertex ij.2)}:=fun a=>
      ⟨(a.val.2,block a.val.1.1 a.val.1.2),symm _ _ a.property⟩
    have inj:Function.Injective code := by
      intro a b same
      have values:=congrArg Subtype.val same
      have left:=congrArg Prod.fst values
      have right:=blockInj (congrArg Prod.snd values)
      exact Subtype.ext (Prod.ext right left)
    have bound:=Fintype.card_le_of_injective code inj
    have eqsum:Fintype.card {a:(Fin L×Fin 4)×Fin (p+1)//edge (Q.vertex (block a.1.1 a.1.2)) (P.vertex a.2)}=
        ∑j:Fin L,value j := by
      let e:{a:(Fin L×Fin 4)×Fin (p+1)//edge (Q.vertex (block a.1.1 a.1.2)) (P.vertex a.2)}≃
        (Σj:Fin L,Σb:Fin 4,{i:Fin (p+1)//edge (Q.vertex (block j b)) (P.vertex i)}):=
        { toFun:=fun a=>⟨a.val.1.1,a.val.1.2,⟨a.val.2,a.property⟩⟩
          invFun:=fun a=>⟨((a.1,a.2.1),a.2.2.val),a.2.2.property⟩
          left_inv:=by intro a;rcases a with ⟨⟨⟨j,b⟩,i⟩,h⟩;rfl
          right_inv:=by intro a;rcases a with ⟨j,b,⟨i,h⟩⟩;rfl }
      simpa only [Fintype.card_sigma,value,contacts] using Fintype.card_congr e
    rw [eqsum] at bound
    have upperContacts:CombSweep.contactCount P Q ≤ p+q+1 := by
      by_contra tooMany
      obtain ⟨R,first,last,_⟩:=CombSweep.extend_two (fun {_ _} e=>symm _ _ e) P Q apart (by omega)
      exact absent ⟨2,by omega,by omega,R,first,last⟩
    exact bound.trans upperContacts
  have existsValue:∃v:Nat,∃j:Fin L,value j=v:=⟨value ⟨0,positive⟩,⟨0,positive⟩,rfl⟩
  obtain ⟨j,eqmin⟩:=Nat.find_spec existsValue
  have minimal (i:Fin L):value j ≤ value i := by
    rw [eqmin]
    exact Nat.find_min' existsValue ⟨i,rfl⟩
  have minSum:L*value j ≤ ∑i:Fin L,value i := by
    have b:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin L)))=>minimal i)
    simpa using b
  have scaled:(q-2)*value j ≤ 4*(p+q+1) := by
    have first:=Nat.mul_le_mul_right (value j) lower
    have second:=Nat.mul_le_mul_left 4 (minSum.trans total)
    have rearrange:4*L*value j=4*(L*value j):=by ring
    rw [rearrange] at first
    exact first.trans second
  have room:4*j.val+3 ≤ q:=by have h:=j.isLt;omega
  let B:Path edge 4:=
    { vertex:=fun b=>Q.vertex ⟨4*j.val+b.val,by have h:=b.isLt;omega⟩
      injective:=by
        intro a b same
        have equal:=congrArg Fin.val (Q.injective same)
        change 4*j.val+a.val=4*j.val+b.val at equal
        exact Fin.ext (by omega)
      step:=by intro b;exact Q.step ⟨4*j.val+b.val,by have h:=b.isLt;omega⟩ }
  exact ⟨4*j.val,room,B,fun _=>rfl,scaled⟩

#check select
#print axioms select
end Erdos556External.FourBlockSelection
