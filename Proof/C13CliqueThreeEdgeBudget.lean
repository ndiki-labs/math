module
import all C13CliqueCycleRoutes
import all C13NoFourPathBudget
import all Erdos556External.KopylovOdd

/-! Christian Hissibini, private. Count the exterior in the absence
of returns of length at least three, and any subset of multiply attached
vertices where the shortest such return is longer than three. -/
namespace Erdos556External.C13CliqueThreeEdgeBudget

open RamseyC12 C12RostaFrame C12CliqueExteriorPaths C13CliqueRestrictedEar
open C12ShortCircumference (relation edge_count)
open RamseyC9 (cycleStep)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem cap_of_short_cycles {n : Nat} (G : RamseyC9.Graph n)
    (short : ¬G.HasCycleAtLeast 5) : G.edgeCount≤2*(n-1) := by
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (B : RamseyC9.VertexSubset n) (mem : B∈blocks.blocks) :
      (G.induced B.vertex).edgeCount≤2*(B.order-1) := by
    by_cases small : B.order≤4
    · have numeric : ∀ q : Fin 5,(RamseyC9.edgePairs q.val).length≤2*(q.val-1) := by decide +kernel
      exact List.countP_le_length.trans (numeric ⟨B.order,by omega⟩)
    have two := (blocks.connected B mem).resolve_left (by omega)
    have short' : ¬(G.induced B.vertex).HasCycleAtLeast 5 := by
      rintro ⟨k,large,v,once,rim⟩
      exact short ⟨k,large,B.vertex∘v,B.injective.comp once,rim⟩
    have h := KopylovOdd.kopylov_odd (m:=2) (G.induced B.vertex) (by decide) (by omega) two short'
    norm_num at h
    omega
  have summed := List.sum_le_sum (fun B mem=>each B mem)
  change (blocks.blocks.map (fun B=>(G.induced B.vertex).edgeCount)).sum≤
    (blocks.blocks.map (fun B=>2*(B.order-1))).sum at summed
  have factor (L : List (RamseyC9.VertexSubset n)) :
      (L.map (fun B=>2*(B.order-1))).sum=2*(L.map (fun B=>B.order-1)).sum := by
    induction L with
    | nil => rfl
    | cons B L ih => simp [ih,Nat.mul_add]
  rw [factor,←blocks.edge_sum] at summed
  have stock := blocks.vertex_budget
  omega

theorem short_exterior {n size : Nat} (G : Graph n) (f : Fin size ↪ Fin n) (stock : 2≤size)
    (S : Finset (Fin n)) (clean : ∀ x∈S,x∉Set.range f)
    (two : (relation G).IsTwoConnected) (noLong : ¬∃ k,3≤k ∧ Nonempty (Route G f k)) :
    G.edgeCountIn S.toList≤2*(S.card-1) := by
  let g (i : Fin S.card) : Fin n := (S.equivFin.symm i).val
  have once : Function.Injective g := fun _ _ eq=>S.equivFin.symm.injective (Subtype.ext eq)
  have aligns (i : Fin S.card) : g i∈S := (S.equivFin.symm i).property
  have order : ((List.finRange S.card).map g).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map once) S.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact ⟨fun ⟨i,eq⟩=>eq ▸ aligns i,fun h=>⟨S.equivFin ⟨x,h⟩,by simp [g]⟩⟩
  have count := G.edgeCountIn_induced g once (List.finRange S.card)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at count
  rw [←count,←edge_count]
  apply cap_of_short_cycles
  rintro ⟨k,large,v,distinct,links⟩
  let R : Rim G k := ⟨⟨g∘v,once.comp distinct⟩,fun i j eq=>by
    have next : cycleStep i 1=j := Fin.ext eq.symm
    have edge := links i
    rw [next] at edge
    change G.adj (g (v i)) (g (v j))=true
    exact edge⟩
  have exterior : Disjoint (Set.range R.vertices) (Set.range f) := Set.disjoint_left.mpr (by
    rintro _ ⟨i,rfl⟩ contact
    exact clean _ (aligns (v i)) contact)
  exact noLong (C13CliqueCycleRoutes.route G f stock two R (by omega) (by omega) exterior)

theorem marked_noFour {n size : Nat} (G : Graph n) (f : Fin size ↪ Fin n) (S : Finset (Fin n))
    (clean : ∀ x∈S,x∉Set.range f) (marked : ∀ x∈S,2≤(attachments G f x).card)
    (noThree : ¬Nonempty (Route G f 3)) : C13NoFourPathBudget.NoFour G S := by
  intro a aS b bS c cS d dS ab ac ad bc bd cd eab ebc ecd
  obtain ⟨u,v,ne,au,dv⟩ := distinct_labels (marked a aS) (show 0<(attachments G f d).card by
    have := marked d dS
    omega)
  let word : Fin 4→Fin n := ![a,b,c,d]
  have once : Function.Injective word := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [word,ne_comm]
  let P : (relation G).SimplePath 3 a d := ⟨word,once,rfl,rfl,by
    intro i
    change G.adj (word i.castSucc) (word i.succ)=true
    fin_cases i <;> assumption⟩
  apply noThree
  refine ⟨⟨a,d,u,v,ne,au,dv,P,?_⟩⟩
  intro i
  have member : word i∈S := by fin_cases i <;> assumption
  exact clean _ member

#print axioms cap_of_short_cycles
#print axioms short_exterior
#print axioms marked_noFour
end Erdos556External.C13CliqueThreeEdgeBudget
