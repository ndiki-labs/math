module
import all C13OddRimBudget
import all C13BipartiteBlock

/-! Christian Hissibini, private. Retain the actual graph outside a
shortest odd rim and all its contact degrees, with their exact labels. -/
namespace Erdos556External.C13RimExterior

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false

structure Exterior {n k : Nat} (G : Graph n) (r : Rim G k) where
  label : Fin (n-k) ↪ Fin n
  fresh : ∀ i,outside r (label i)
  exhaustive : ∀ x,outside r x → ∃ i,label i=x

noncomputable def Exterior.graph {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r) :
    Graph (n-k) := G.induced E.label E.label.injective

def Exterior.contact {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r) (i : Fin (n-k)) : Nat :=
  (touches r (E.label i)).card

theorem exists_exterior {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (shorter : MissingShorterOdd G k) :
    ∃ E : Exterior G r,G.edgeCount ≤ k+(∑ i,E.contact i)+E.graph.edgeCount := by
  classical
  let C := (List.finRange k).map r.vertices
  let U := (List.finRange n).filter (fun x=>decide (outside r x))
  have out (x : Fin n) : x∈U ↔ outside r x := by
    simp only [U,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have partition (x : Fin n) : x∈C ∨ x∈U := by
    by_cases was : ∃ i,r.vertices i=x
    · obtain ⟨i,atX⟩ := was
      exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,atX⟩)
    exact Or.inr ((out x).mpr fun i equal=>was ⟨i,equal⟩)
  have apart (x : Fin n) (inU : x∈U) (y : Fin n) (inC : y∈C) : x≠y := by
    intro same
    obtain ⟨i,_,rAt⟩ := List.mem_map.mp inC
    exact (out x).mp inU i (rAt.trans same.symm)
  have Uonce : U.Nodup := (List.nodup_finRange n).filter _
  have Conce : C.Nodup := (List.nodup_finRange k).map r.vertices.injective
  have cover : (U++C).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨Uonce,Conce,apart⟩)
      (List.nodup_finRange n)).mpr
    intro x
    exact ⟨fun _=>List.mem_finRange _,fun _=>List.mem_append.mpr (partition x).symm⟩
  have nSplit : U.length+k=n := by
    have eq := cover.length_eq
    simpa only [List.length_append,List.length_finRange,C,List.length_map] using eq
  have lengthU : U.length=n-k := by omega
  let f (i : Fin (n-k)) := U[i.val]'(by have h:=i.isLt;omega)
  have once : Function.Injective f := by
    intro a b same
    exact Fin.ext (Uonce.eq_of_getElem_eq (by have h:=a.isLt;omega) (by have h:=b.isLt;omega) same)
  have listed : (List.finRange (n-k)).map f=U := by
    apply List.ext_getElem
    · simp [lengthU]
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,f]
      rfl
  let E : Exterior G r :=
    { label := ⟨f,once⟩
      fresh := by
        intro i
        apply (out _).mp
        rw [←listed]
        exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
      exhaustive := by
        intro x hx
        have inside := (out x).mpr hx
        rw [←listed] at inside
        obtain ⟨i,_,same⟩ := List.mem_map.mp inside
        exact ⟨i,same⟩ }
  refine ⟨E,?_⟩
  have extEdges := G.edgeCountIn_induced f once (List.finRange (n-k))
  rw [Graph.edgeCountIn_finRange,listed] at extEdges
  change E.graph.edgeCount=G.edgeCountIn U at extEdges
  have intEdges := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange] at intEdges
  change (G.induced r.vertices r.vertices.injective).edgeCount=G.edgeCountIn C at intEdges
  have noChords := rim_ceiling G r odd shorter
  rw [intEdges] at noChords
  have across : G.cutCount U C=∑ i,E.contact i := by
    change (U.map (G.degreeIn C)).sum=∑ i,E.contact i
    rw [←listed,List.map_map]
    have point : G.degreeIn C ∘ f=E.contact := by
      funext i
      exact C12RimCounting.attachment_count G r (f i)
    rw [point,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have whole := (G.edgeCountIn_perm cover).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append,←extEdges,across] at whole
  omega

theorem Exterior.missing {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (shorter : MissingShorterOdd G k) : MissingShorterOdd E.graph k := by
  intro j odd less
  rintro ⟨f,once,links⟩
  exact shorter j odd less ⟨E.label ∘ f,E.label.injective.comp once,links⟩

theorem Exterior.cap {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (shorter : MissingShorterOdd G k) (i : Fin (n-k)) :
    E.contact i≤2 := at_most_two_contacts G r odd large shorter _ (E.fresh i)

theorem Exterior.stable_cap {n k a : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (stable : StableCap (relation G) a) : StableCap (relation E.graph) a := by
  intro S noEdges
  have bound := stable (S.map E.label) (by
    intro u hu v hv edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact noEdges i hi j hj edge)
  rwa [Finset.card_map] at bound

#print axioms exists_exterior

end Erdos556External.C13RimExterior
