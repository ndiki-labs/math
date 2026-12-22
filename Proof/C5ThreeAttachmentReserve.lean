module
public meta import Lean.PrivateName
import all C5ZeroAttachmentReserve

/-! Christian Hissibini, private. Every five-vertex set in a
pentagon-free graph contains three vertices inducing at most a single
edge. Otherwise its missing edges form a matching, which an actual
pentagon can bypass. -/
namespace Erdos556External.C5ThreeAttachmentReserve

open RamseyC12 C12RimSplice C12ShortCircumference C5ArrangeMatching
set_option autoImplicit false
set_option maxRecDepth 16384

macro "reserveCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

private theorem triple {n : Nat} (H : RamseyC9.Graph n) (a b c : Fin n)
    (ab : ¬H.Adj a b) (ac : ¬H.Adj a c) :
    UniqueNeighbour H ({a,b,c} : Finset (Fin n)) := by
  have ba : ¬H.Adj b a := fun edge=>ab (H.symmetric edge)
  have ca : ¬H.Adj c a := fun edge=>ac (H.symmetric edge)
  intro x hx y hy z hz xy xz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    simp_all [H.loopless]

theorem recruit {n : Nat} (G : Graph n) (avoid : ¬G.ContainsCycle 5)
    (Z : Finset (Fin n)) (enough : 5≤Z.card) :
    ∃ W⊆Z,W.card=3 ∧ UniqueNeighbour (relation G) W := by
  classical
  let H := relation G
  by_contra! missing
  have all (a b c : Fin n) (aZ : a∈Z) (bZ : b∈Z) (cZ : c∈Z)
      (ab : a≠b) (ac : a≠c) (bc : b≠c) (noAB : ¬H.Adj a b) : H.Adj a c := by
    by_contra! noAC
    have cover : ({a,b,c} : Finset (Fin n))⊆Z := by simp [Finset.insert_subset_iff,aZ,bZ,cZ]
    have count : ({a,b,c} : Finset (Fin n)).card=3 := by simp [ab,ac,bc]
    exact missing _ cover count (triple H a b c noAB noAC)
  by_cases complete : ∀ a∈Z,∀ b∈Z,a≠b → H.Adj a b
  · let labels (i : Fin 5) : Fin n := (Z.equivFin.symm ⟨i.val,i.isLt.trans_le enough⟩).val
    have once : Function.Injective labels := by
      intro i j eq
      apply Fin.ext
      exact congrArg (fun t : Fin Z.card=>t.val) (Z.equivFin.symm.injective (Subtype.ext eq))
    have belongs (i : Fin 5) : labels i∈Z := (Z.equivFin.symm ⟨i.val,i.isLt.trans_le enough⟩).property
    have notNext : ∀ i : Fin 5,i≠Erdos556.next i := by decide +kernel
    apply avoid
    apply (exact_iff G).mp
    exact ⟨labels,once,fun i=>complete _ (belongs i) _ (belongs (Erdos556.next i)) (once.ne (notNext i))⟩
  push_neg at complete
  obtain ⟨a,aZ,b,bZ,ab,missingAB⟩ := complete
  let R := (Z.erase a).erase b
  have bIn : b∈Z.erase a := Finset.mem_erase.mpr ⟨ab.symm,bZ⟩
  have ample : 3≤R.card := by
    change 3≤((Z.erase a).erase b).card
    rw [Finset.card_erase_of_mem bIn,Finset.card_erase_of_mem aZ]
    omega
  let labels (i : Fin 3) : Fin n := (R.equivFin.symm ⟨i.val,i.isLt.trans_le ample⟩).val
  have once : Function.Injective labels := by
    intro i j eq
    apply Fin.ext
    exact congrArg (fun t : Fin R.card=>t.val) (R.equivFin.symm.injective (Subtype.ext eq))
  have inside (i : Fin 3) : labels i∈R := (R.equivFin.symm ⟨i.val,i.isLt.trans_le ample⟩).property
  have orig (x : Fin n) (hx : x∈R) : x∈Z ∧ a≠x ∧ b≠x :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm,(Finset.mem_erase.mp hx).1.symm⟩
  have fromA (x : Fin n) (hx : x∈R) : H.Adj a x :=
    all a b x aZ bZ (orig x hx).1 ab (orig x hx).2.1 (orig x hx).2.2 missingAB
  have fromB (x : Fin n) (hx : x∈R) : H.Adj b x :=
    all b a x bZ aZ (orig x hx).1 ab.symm (orig x hx).2.2 (orig x hx).2.1 (fun ba=>missingAB (H.symmetric ba))
  let d := labels 0
  let e := labels 1
  let c := labels 2
  have de : d≠e := once.ne (by decide)
  have dc : d≠c := once.ne (by decide)
  have ec : e≠c := once.ne (by decide)
  have build (x y : Fin n) (xIn : x∈R) (yIn : y∈R) (cx : x≠c) (cy : y≠c)
      (xy : H.Adj x y) : False := by
    exact avoid ((reserveCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
      G a c b x y (fromA c (inside 2)) (H.symmetric (fromB c (inside 2))) (fromB x xIn) xy
      (H.symmetric (fromA y yIn)) ab (orig x xIn).2.1 cx.symm cy.symm (orig y yIn).2.2)
  by_cases edge : H.Adj d e
  · exact build d e (inside 0) (inside 1) dc ec edge
  have another : H.Adj d c := all d e c (orig _ (inside 0)).1 (orig _ (inside 1)).1
    (orig _ (inside 2)).1 de dc ec edge
  exact avoid ((reserveCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G a e b d c (fromA e (inside 1)) (H.symmetric (fromB e (inside 1))) (fromB d (inside 0))
    another (H.symmetric (fromA c (inside 2))) ab (orig d (inside 0)).2.1 de.symm ec (orig c (inside 2)).2.2)

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C5ThreeAttachmentReserve
