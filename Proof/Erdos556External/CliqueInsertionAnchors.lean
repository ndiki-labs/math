module
import all Erdos556.CommonNeighbourPools

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, insertion of t exterior vertices in
a clique: recruit TWO distinct neighbours per vertex, with all2t anchors
globally distinct. This constructs the real assignment rather than assuming
it from the degree count. The later cycle insertion is a separate lemma.
-/
namespace Erdos556External.CliqueInsertionAnchors

open Erdos556 CommonNeighbourPools

theorem recruit_pairs {N t : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (W : Fin t → Fin N) (colour : EdgeColouring N) (c : Fin 3)
    (degree : ∀ j,2*t ≤ (neighbours vertices colour c (W j)).length) :
    ∃ anchors : Fin (2*t) → Fin N,Function.Injective anchors ∧
      (∀ i,anchors i ∈ vertices) ∧
      ∀ i,colour (W ⟨i.val/2,by omega⟩) (anchors i)=c := by
  let choices := fun i : Fin (2*t) => neighbours vertices colour c (W ⟨i.val/2,by omega⟩)
  obtain ⟨anchors,injective,member⟩ := DistinctRepresentatives.select (2*t) choices
    (fun _ => distinct.filter _) (fun _ => degree _)
  refine ⟨anchors,injective,?_,?_⟩
  · intro i
    exact (List.mem_filter.mp (member i)).1
  · intro i
    exact of_decide_eq_true (List.mem_filter.mp (member i)).2

def anchorSlot {t : Nat} (i : Fin (3*t)) : Fin (2*t) :=
  ⟨2*(i.val/3)+(if i.val%3=0 then 0 else 1),by split <;> omega⟩

def tripleVertex {N t : Nat} (W : Fin t → Fin N) (anchors : Fin (2*t) → Fin N)
    (i : Fin (3*t)) : Fin N :=
  if middle : i.val%3=1 then W ⟨i.val/3,by omega⟩
  else anchors (anchorSlot i)

theorem triples_injective {N t : Nat} (W : Fin t → Fin N) (anchors : Fin (2*t) → Fin N)
    (witnessDistinct : Function.Injective W) (anchorDistinct : Function.Injective anchors)
    (apart : ∀ j i,W j ≠ anchors i) : Function.Injective (tripleVertex W anchors) := by
  intro i j same
  unfold tripleVertex at same
  split at same <;> split at same
  · have equal : i.val/3=j.val/3 := congrArg (fun k : Fin t => k.val) (witnessDistinct same)
    exact Fin.ext (by omega)
  · exact False.elim (apart _ _ same)
  · exact False.elim (apart _ _ same.symm)
  · have equal : 2*(i.val/3)+(if i.val%3=0 then 0 else 1)=
        2*(j.val/3)+(if j.val%3=0 then 0 else 1) :=
        congrArg (fun k : Fin (2*t) => k.val) (anchorDistinct same)
    split at equal <;> split at equal <;> exact Fin.ext (by omega)

theorem triples_form_path {N t : Nat} (vertices : List (Fin N))
    (W : Fin t → Fin N) (anchors : Fin (2*t) → Fin N)
    (witnessDistinct : Function.Injective W) (anchorDistinct : Function.Injective anchors)
    (apart : ∀ j i,W j ≠ anchors i) (inside : ∀ i,anchors i ∈ vertices)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c)
    (attachments : ∀ i,colour (W ⟨i.val/2,by omega⟩) (anchors i)=c) :
    ∃ path : OddWindows.Path (fun x y => colour x y=c) (3*t),
      ∀ i,path.vertex i=tripleVertex W anchors i := by
  have injective := triples_injective W anchors witnessDistinct anchorDistinct apart
  have cliqueMember : ∀ i : Fin (3*t),i.val%3 ≠ 1 → tripleVertex W anchors i ∈ vertices := by
    intro i notMiddle
    simp only [tripleVertex,dif_neg notMiddle]
    exact inside _
  refine ⟨⟨tripleVertex W anchors,injective,?_⟩,fun _ => rfl⟩
  intro i
  by_cases first : i.val%3=0
  · have next : (i.val+1)%3=1 := by omega
    have half : (i.val+1)/3=i.val/3 := by omega
    have witness : (2*(i.val/3))/2=i.val/3 := by omega
    have attach := attachments ⟨2*(i.val/3),by omega⟩
    have reversed := (symmetric _ _).trans attach
    simpa [tripleVertex,anchorSlot,first,next,half,witness] using reversed
  by_cases middle : i.val%3=1
  · have next : (i.val+1)%3=2 := by omega
    have half : (i.val+1)/3=i.val/3 := by omega
    have witness : (2*(i.val/3)+1)/2=i.val/3 := by omega
    have attach := attachments ⟨2*(i.val/3)+1,by omega⟩
    simpa [tripleVertex,anchorSlot,middle,next,half,witness] using attach
  · have last : i.val%3=2 := by omega
    have next : (i.val+1)%3=0 := by omega
    have firstIn := cliqueMember (⟨i.val,by omega⟩ : Fin (3*t)) middle
    have nextIn := cliqueMember (⟨i.val+1,by omega⟩ : Fin (3*t)) (by
      change (i.val+1)%3 ≠ 1
      omega)
    apply clique _ firstIn _ nextIn
    intro same
    have indexSame : (⟨i.val,by omega⟩ : Fin (3*t))=⟨i.val+1,by omega⟩ := injective same
    have impossible : i.val=i.val+1 := congrArg (fun k : Fin (3*t) => k.val) indexSame
    omega

theorem triples_ends {N t : Nat} (positive : 0 < t)
    (W : Fin t → Fin N) (anchors : Fin (2*t) → Fin N) :
    tripleVertex W anchors ⟨0,by omega⟩=anchors ⟨0,by omega⟩ ∧
      tripleVertex W anchors ⟨3*t-1,by omega⟩=anchors ⟨2*t-1,by omega⟩ := by
  constructor
  · simp [tripleVertex,anchorSlot]
  · have phase : (3*t-1)%3=2 := by omega
    have slot : 2*((3*t-1)/3)+1=2*t-1 := by omega
    simp [tripleVertex,anchorSlot,phase,slot]

#check recruit_pairs
#print axioms recruit_pairs
#check triples_injective
#print axioms triples_injective
#check triples_form_path
#print axioms triples_form_path
#check triples_ends
#print axioms triples_ends

end Erdos556External.CliqueInsertionAnchors
