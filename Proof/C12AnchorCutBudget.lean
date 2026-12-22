module
import all C12TwoRimSpokes
import all RamseyC12.PrivateBudget
import all RamseyC12.Cuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Christian Hissibini, private. Charge the exterior degree of a
specified anchor to the actual cut from a prescribed subset of a rim. -/
namespace Erdos556External.C12AnchorCutBudget

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed
open scoped BigOperators
set_option autoImplicit false

def hits {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) : Nat :=
  (S.filter (fun y=>G.adj x y=true)).card

theorem whole {n : Nat} (G : Graph n) (x : Fin n) : hits G Finset.univ x=G.degree x := by
  classical
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun y=>G.adj x y=true)
  have equiv : (fun y=>decide (G.adj x y=true))=G.adj x := by
    funext y
    cases G.adj x y <;> rfl
  rw [equiv] at h
  simpa [hits,Graph.degree,Graph.degreeIn] using h

theorem hit_attachments {n k : Nat} (G : Graph n) (r : Rim G k) (S : Finset (Fin k)) (x : Fin n) :
    hits G (S.map r.vertices) x=(touches r x∩S).card := by
  classical
  unfold hits
  have sets :
      (S.map r.vertices).filter (fun y=>G.adj x y=true)=(touches r x∩S).map r.vertices := by
    ext y
    constructor
    · rintro hy
      obtain ⟨selected,link⟩ := Finset.mem_filter.mp hy
      obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp selected
      refine Finset.mem_map.mpr ⟨i,Finset.mem_inter.mpr ⟨?_,hi⟩,eq⟩
      apply (touches_iff r x i).mpr
      rw [eq,G.symm]
      exact link
    rintro hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨attached,inS⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,inS,rfl⟩,
      (G.symm _ _).trans ((touches_iff r x i).mp attached)⟩
  rw [sets,Finset.card_map]

private theorem unions {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (x : Fin n)
    (apart : Disjoint A B) : hits G (A∪B) x=hits G A x+hits G B x := by
  unfold hits
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem transverse {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    ∑ x∈A,hits G B x = ∑ y∈B,hits G A y := by
  classical
  have converted (S : Finset (Fin n)) (x : Fin n) :
      hits G S x=∑ y∈S,if G.adj x y=true then (1:Nat) else 0 := by
    rw [←Finset.sum_filter]
    simp [hits]
  simp_rw [converted]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [G.symm x y]

theorem budget {n k : Nat} (G : Graph n) (r : Rim G k) (large : 23≤n)
    (minimal : MinimalAbove ceiling G) (x : Fin n) (fresh : outside r x)
    (S : Finset (Fin k)) (ordinary adjacent : Nat) (difference : adjacent≤ordinary)
    (ext : ∀ y,outside r y → y≠x → (touches r y∩S).card≤ordinary)
    (extEdge : ∀ y,outside r y → y≠x → G.adj x y=true → (touches r y∩S).card≤adjacent) :
    S.card*(step n+1)+((step n+1)-(touches r x).card)*(ordinary-adjacent) ≤
      (∑ i∈S,hits G (Finset.univ.map r.vertices) (r.vertices i))+
        (touches r x∩S).card+(n-k-1)*ordinary := by
  classical
  let C : Finset (Fin n) := Finset.univ.map r.vertices
  let T := S.map r.vertices
  let E := (Finset.univ \ C).erase x
  let A := E.filter (fun y=>G.adj x y=true)
  let B := E \ A
  have missingC : x∉C := by
    intro has
    obtain ⟨i,_,same⟩ := Finset.mem_map.mp has
    exact fresh i same
  have inExterior (y : Fin n) (hy : y∈E) : outside r y := by
    intro i eq
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).2
      (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have inRemaining (y : Fin n) (hy : y∈E) : y≠x := (Finset.mem_erase.mp hy).1
  have separateInner : Disjoint C ({x}∪E) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    rcases Finset.mem_union.mp hy' with atX | later
    · exact missingC (by simpa only [Finset.mem_singleton.mp atX] using hy)
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp later).2).2 hy
  have separateAnchor : Disjoint ({x}:Finset (Fin n)) E := by
    apply Finset.disjoint_left.mpr
    intro y hy later
    exact inRemaining y later (Finset.mem_singleton.mp hy)
  have joined : C∪({x}∪E)=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    by_cases belongs : y∈C
    · exact Finset.mem_union_left _ belongs
    by_cases equal : y=x
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr equal))
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_erase.mpr ⟨equal,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,belongs⟩⟩))
  have Csize : C.card=k := by simp [C]
  have Esize : E.card=n-k-1 := by
    have total := congrArg Finset.card joined
    rw [Finset.card_union_of_disjoint separateInner,Finset.card_union_of_disjoint separateAnchor,
      Csize,Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at total
    omega
  have split (y : Fin n) : G.degree y=hits G C y+hits G {x} y+hits G E y := by
    rw [←whole,←joined,unions G C _ y separateInner,unions G {x} E y separateAnchor,Nat.add_assoc]
  have chargeX : hits G C x=(touches r x).card := by
    simpa [C] using hit_attachments G r Finset.univ x
  have self : hits G ({x}:Finset (Fin n)) x=0 := by simp [hits,G.loopless]
  have dX := split x
  rw [chargeX,self,Nat.add_zero] at dX
  have neighbors : hits G E x=A.card := rfl
  have minX := minimal_degree_floor G minimal large x
  have minimumA : step n+1-(touches r x).card≤A.card := by omega
  have apartAB : Disjoint A B := Finset.disjoint_sdiff
  have splitOuter : A∪B=E := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have cardinalOuter : A.card+B.card=E.card := by
    rw [←Finset.card_union_of_disjoint apartAB,splitOuter]
  have outerCount : (∑ y∈E,hits G T y)≤A.card*adjacent+B.card*ordinary := by
    have atA (y : Fin n) (hy : y∈A) : hits G T y≤adjacent := by
      have ⟨inE,link⟩ := Finset.mem_filter.mp hy
      rw [hit_attachments]
      exact extEdge y (inExterior y inE) (inRemaining y inE) link
    have atB (y : Fin n) (hy : y∈B) : hits G T y≤ordinary := by
      have inside := (Finset.mem_sdiff.mp hy).1
      rw [hit_attachments]
      exact ext y (inExterior y inside) (inRemaining y inside)
    have countA := Finset.sum_le_sum (s:=A) (fun y hy=>atA y hy)
    have countB := Finset.sum_le_sum (s:=B) (fun y hy=>atB y hy)
    simp only [Finset.sum_const,nsmul_eq_mul] at countA countB
    rw [←splitOuter,Finset.sum_union apartAB]
    exact Nat.add_le_add countA countB
  have debt : (step n+1-(touches r x).card)*(ordinary-adjacent) ≤ A.card*(ordinary-adjacent) :=
    Nat.mul_le_mul_right _ minimumA
  have paid : A.card*adjacent+B.card*ordinary+A.card*(ordinary-adjacent)=E.card*ordinary := by
    rw [show A.card*adjacent+B.card*ordinary+A.card*(ordinary-adjacent)=
      A.card*(adjacent+(ordinary-adjacent))+B.card*ordinary by
        rw [Nat.mul_add];ac_rfl]
    rw [Nat.add_sub_of_le difference,←Nat.add_mul,cardinalOuter]
  have lower := Finset.sum_le_sum (s:=T) (fun y _=>minimal_degree_floor G minimal large y)
  simp only [Finset.sum_const,nsmul_eq_mul] at lower
  have Tsize : T.card=S.card := Finset.card_map r.vertices
  rw [Tsize] at lower
  have sums : (∑ y∈T,G.degree y)=
      (∑ i∈S,hits G C (r.vertices i))+hits G T x+(∑ y∈E,hits G T y) := by
    simp_rw [split,Finset.sum_add_distrib]
    rw [transverse G T {x},transverse G T E,Finset.sum_singleton]
    simp only [T,Finset.sum_map]
  have pointCount : hits G T x=(touches r x∩S).card := hit_attachments G r S x
  rw [sums,pointCount] at lower
  change S.card*(step n+1) ≤
    (∑ i∈S,hits G C (r.vertices i))+(touches r x∩S).card+(∑ y∈E,hits G T y) at lower
  rw [Esize] at paid
  change S.card*(step n+1)+(step n+1-(touches r x).card)*(ordinary-adjacent) ≤
    (∑ i∈S,hits G C (r.vertices i))+(touches r x∩S).card+(n-k-1)*ordinary
  omega

#print axioms budget

end Erdos556External.C12AnchorCutBudget
