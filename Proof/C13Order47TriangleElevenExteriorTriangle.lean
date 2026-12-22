module
import all C13Order47TriangleElevenSmall
import all C13Order47TriangleElevenBipartite
import all C13ActualGirth

/-! A dense exterior on the short-core frontier contains an actual
triangle. The shortest-odd-rim cut consumes the hereditary bound on
the complement of its real vertex set. -/
namespace Erdos556External.C13Order47TriangleElevenExteriorTriangle

open RamseyC12 C13ShortestOddRim C12RostaFrame C12RimSplice C12RostaRed
open C12ShortCircumference (relation)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def tailCap (m : Nat) : Nat :=
  if 25≤m then C13Order47TriangleElevenDense.threshold m-1 else C13SmallCliqueExteriorCaps.cap m

private theorem floorTable : ∀ k : Fin 33,5≤k.val →
    k.val+2*(32-k.val)+tailCap (32-k.val)≤229 := by decide +kernel

theorem actual {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) :
    (inducedExterior G (exterior T)).ContainsCycle 3 := by
  classical
  let W := exterior T
  have wSize : W.card=32 := width
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  have eF : F.edgeCount=G.edgeCountIn W.toList := (oldExteriorEdges%) G W
  have facts := C13Order47TriangleElevenSmall.structureOf tri eleven width avoid dense cash
  have high : 231≤G.edgeCountIn W.toList := facts.1
  have odd : ¬(relation F).Bipartite :=
    fun bip=>C13Order47TriangleElevenBipartite.excludes tri eleven width avoid dense cash bip high
  obtain ⟨k,low,parity,⟨r⟩,shorter⟩ := C13ActualGirth.actual_shortest_odd F odd
  by_cases three : k=3
  · exact three ▸ exactRim F r
  have five : 5≤k := by omega
  have hi : k≤32 := by
    have le : k≤W.card := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
    omega
  let C := Finset.univ.map r.vertices
  let U : Finset (Fin W.card) := Cᶜ
  let S := U.map tag
  have cover : C∪U=Finset.univ := Finset.union_compl _
  have apart : Disjoint C U := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have cSize : C.card=k := by simp [C]
  have uSize : U.card=32-k := by
    have both := Finset.card_union_of_disjoint apart
    rw [cover,Finset.card_univ,Fintype.card_fin,cSize] at both
    omega
  have sSize : S.card=32-k := by simp [S,uSize]
  have sSub : S⊆W := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact (W.equivFin.symm y).property
  have tailBound : G.edgeCountIn S.toList≤tailCap (32-k) := by
    unfold tailCap
    split
    · rename_i large
      have exactSize : 25≤S.card := by rw [sSize];exact large
      have cap := C13Order47TriangleElevenDense.hereditary tri eleven width avoid dense cash S sSub exactSize
      rw [sSize] at cap
      omega
    have cap := C13SmallCliqueExteriorCaps.paid G S (by omega) avoid
    rwa [sSize] at cap
  have uEdges : F.edgeCountIn U.toList=G.edgeCountIn S.toList := by
    have order : S.toList.Perm (U.toList.map tag) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((Finset.nodup_toList _).map tag.injective)).mpr
      intro x
      simp [S]
    unfold F inducedExterior
    exact (G.edgeCountIn_induced tag tag.injective U.toList).trans (G.edgeCountIn_perm order).symm
  have cEdges : F.edgeCountIn C.toList≤k := by
    have order : C.toList.Perm ((List.finRange k).map r.vertices) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((List.nodup_finRange _).map r.vertices.injective)).mpr
      intro x
      simp [C]
    have same := F.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
    rw [Graph.edgeCountIn_finRange] at same
    rw [F.edgeCountIn_perm order,←same]
    exact rim_ceiling F r parity shorter
  have fee (x : Fin W.card) (hx : x∈U) : (row F C x).card≤2 := by
    have fresh : outside r x := fun i eq=>Finset.mem_compl.mp hx
      (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
    have ptr (i : Fin k) : i∈touches r x ↔ r.vertices i∈row F C x :=
      ⟨fun b=>Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        (F.symm x (r.vertices i)).trans ((touches_iff r x i).mp b)⟩,
       fun b=>(touches_iff r x i).mpr ((F.symm (r.vertices i) x).trans (Finset.mem_filter.mp b).2)⟩
    have eq : (touches r x).map r.vertices=row F C x := by
      ext y
      constructor
      · rintro hy
        obtain ⟨i,seen,rfl⟩ := Finset.mem_map.mp hy
        exact (ptr i).mp seen
      rintro hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_map.mpr ⟨i,(ptr i).mpr hy,rfl⟩
    rw [←eq,Finset.card_map]
    exact at_most_two_contacts F r parity five shorter x fresh
  have cross : directed F U C≤2*(32-k) := by
    rw [directed_rows]
    have price := Finset.sum_le_sum fee
    rw [Finset.sum_const,Nat.nsmul_eq_mul,uSize,Nat.mul_comm] at price
    exact price
  have split := (liveEdgeSplit%) F U C apart.symm
  change F.edgeCountIn (U∪C).toList=F.edgeCountIn U.toList+F.edgeCountIn C.toList+directed F U C at split
  rw [Finset.union_comm U C,cover] at split
  have full : F.edgeCountIn (Finset.univ : Finset (Fin W.card)).toList=F.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply F.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp)
  rw [full,eF,uEdges] at split
  have top := floorTable ⟨k,by omega⟩ five
  change k+2*(32-k)+tailCap (32-k)≤229 at top
  clear * - high split cEdges cross tailBound top
  omega

#print axioms actual
end Erdos556External.C13Order47TriangleElevenExteriorTriangle
