module
import all C13CliqueCycleRoutes
import all C13CliqueEightAttachmentCharge
import all Erdos556External.KopylovOdd

/-! Christian Hissibini, private. Without a four-edge exterior
return, a cycle of length at least seven is impossible outside the clique. -/
namespace Erdos556External.C13CliqueEightShortBudget

open RamseyC12 C12RostaFrame C13CliqueRestrictedEar
open C13CliqueNineShortBudget C13CliqueEightAttachmentCharge C12CliqueExteriorPaths
open C12ShortCircumference (relation edge_count)
open C13PartitionEdgeLedger (directed)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem cap_of_short_cycles {n : Nat} (G : RamseyC9.Graph n)
    (short : ¬G.HasCycleAtLeast 7) : G.edgeCount ≤ 3*(n-1) := by
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (B : RamseyC9.VertexSubset n) (mem : B∈blocks.blocks) :
      (G.induced B.vertex).edgeCount ≤ 3*(B.order-1) := by
    by_cases small : B.order ≤ 6
    · have numeric : ∀ q : Fin 7,(RamseyC9.edgePairs q.val).length ≤ 3*(q.val-1) := by decide +kernel
      exact List.countP_le_length.trans (numeric ⟨B.order,by omega⟩)
    have two := (blocks.connected B mem).resolve_left (by omega)
    have short' : ¬(G.induced B.vertex).HasCycleAtLeast 7 := by
      rintro ⟨k,large,v,once,rim⟩
      exact short ⟨k,large,B.vertex∘v,B.injective.comp once,rim⟩
    have h := KopylovOdd.kopylov_odd (m:=3) (G.induced B.vertex) (by decide) (by omega) two short'
    have five : Nat.choose 5 2=10 := by decide
    norm_num [five] at h
    omega
  have summed := List.sum_le_sum (fun B mem=>each B mem)
  change (blocks.blocks.map (fun B=>(G.induced B.vertex).edgeCount)).sum≤
    (blocks.blocks.map (fun B=>3*(B.order-1))).sum at summed
  have factor (L : List (RamseyC9.VertexSubset n)) :
      (L.map (fun B=>3*(B.order-1))).sum=3*(L.map (fun B=>B.order-1)).sum := by
    induction L with
    | nil => rfl
    | cons B L ih => simp [ih,Nat.mul_add]
  rw [factor,←blocks.edge_sum] at summed
  have stock := blocks.vertex_budget
  omega

theorem short_exterior {n size : Nat} (G : Graph n) (f : Fin size ↪ Fin n) (stock : 2 ≤ size)
    (S : Finset (Fin n)) (clean : ∀ x∈S,x∉Set.range f)
    (two : (relation G).IsTwoConnected) (noLong : ¬∃ k,4 ≤ k ∧ Nonempty (Route G f k)) :
    G.edgeCountIn S.toList ≤ 3*(S.card-1) := by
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


theorem excludes {n : Nat} (G : Graph n) (lo : 38 ≤ n) (hi : n ≤ 49)
    (dense : C13OddRimBudget.manuscriptFloor n ≤ G.edgeCount)
    (two : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13) (f : Fin 8 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noNine : ¬∃ g : Fin 9 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (noLong : ¬∃ k,4 ≤ k ∧ Nonempty (Route G f k)) : False := by
  classical
  let K := cliqueSet f
  let R := Kᶜ
  have sizeK : K.card=8 := by simp [K,cliqueSet]
  have sizeR : R.card=n-8 := by simp [R,Finset.card_compl,sizeK]
  have outside (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
  have apart : Disjoint K R := Finset.disjoint_left.mpr (fun _ hx hr=>(Finset.mem_compl.mp hr) hx)
  have covers : K∪R=Finset.univ := Finset.union_compl _
  have tally := C13CliqueTenRowLedger.quad G K R ∅ ∅ apart (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simpa using covers)
  simp [directed,Graph.edgeCountIn] at tally
  have total : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn R.toList+directed G R K := by
    rw [C13CliqueTenRowLedger.directed_rows]
    exact tally
  have inK : G.edgeCountIn K.toList ≤ 28 := by
    have count := edges_cap G K
    rw [sizeK] at count
    exact count.trans (by decide +kernel)
  have outR := short_exterior G f (by decide) R outside two noLong
  have contacts := paid G f R outside clique noNine avoid
  change directed G R K ≤ _ at contacts
  have first := Finset.card_le_card (Finset.filter_subset (fun z=>0 < (attachments G f z).card) R)
  have extra := mono (Finset.card_le_card (Finset.filter_subset (fun z=>2 ≤ (attachments G f z).card) R))
  have checked : ∀ i : Fin 50,38 ≤ i.val →
      28+(i.val-8)+3*(i.val-8-1)+bound (i.val-8) < C13OddRimBudget.manuscriptFloor i.val := by decide +kernel
  have gap := checked ⟨n,by omega⟩ lo
  change 28+(n-8)+3*(n-8-1)+bound (n-8) < C13OddRimBudget.manuscriptFloor n at gap
  rw [←sizeR] at gap
  omega

#print axioms excludes
end Erdos556External.C13CliqueEightShortBudget
