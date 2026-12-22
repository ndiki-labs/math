module
import all C13Order47TriangleElevenExteriorBlock
import all C13Order47TriangleElevenExteriorReturn
import all C13Order47TriangleElevenSecondReturn

/-! Finish the short-core case by applying the triangle-return bound
to the full exterior block recruited from the original graph. -/
namespace Erdos556External.C13Order47TriangleElevenComplete

open RamseyC12 C12RostaFrame
open C12ShortCircumference (relation)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0

theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (core : G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤28) : False := by
  classical
  let W := exterior T
  let F := inducedExterior G W
  let v : C13Order43MotifEmbedding.ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  have ledger := C13Order47TriangleElevenLarge.ledger v
  have cash : G.edgeCount≤28+G.edgeCountIn W.toList+
      (∑ z∈W,(C13Order43MotifPaid.support v z).length) := by
    change G.edgeCount=G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList+G.edgeCountIn W.toList+
      (∑ z∈W,(C13Order43MotifPaid.support v z).length) at ledger
    omega
  obtain ⟨BSet,B,_,order,two⟩ :=
    C13Order47TriangleElevenExteriorBlock.fullBlock tri eleven width avoid dense cash
  obtain ⟨r,distinct,links⟩ :=
    C13Order47TriangleElevenExteriorTriangle.actual tri eleven width avoid dense cash
  let J := F.induced B.vertex B.injective
  let toF : Fin B.order ↪ Fin W.card := ⟨B.vertex,B.injective⟩
  let toG := toF.trans (exteriorEmbedding W)
  have sizeW : W.card=32 := width
  let reindex := finCongr (sizeW.trans order.symm)
  let lift : Fin W.card → Fin W.card := fun i=>toF (reindex i)
  have once : Function.Injective lift := toF.injective.comp reindex.injective
  have onto : Function.Surjective toF := by
    intro x
    obtain ⟨j,eq⟩ := Finite.surjective_of_injective once x
    exact ⟨reindex j,eq⟩
  have counts : J.edgeCount=F.edgeCount := by
    have perm : ((List.finRange B.order).map toF).Perm (List.finRange W.card) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map toF.injective) (List.nodup_finRange _)).mpr
      intro x
      exact ⟨fun _=>List.mem_finRange _,fun _=>by
        obtain ⟨i,eq⟩ := onto x
        exact List.mem_map.mpr ⟨i,List.mem_finRange _,eq⟩⟩
    have eq := F.edgeCountIn_induced toF toF.injective (List.finRange B.order)
    rw [Graph.edgeCountIn_finRange,F.edgeCountIn_perm perm,Graph.edgeCountIn_finRange] at eq
    exact eq
  have eJ : 231≤J.edgeCount := by
    have h := C13Order47TriangleElevenSmall.structureOf tri eleven width avoid dense cash
    rw [counts,(oldExteriorEdges%) G W]
    exact h.1
  have conn : (relation J).IsTwoConnected := two
  have avoidJ : ¬J.ContainsCycle 13 := fun ⟨g,inj,edges⟩=>
    avoid ⟨toG∘g,toG.injective.comp inj,edges⟩
  have maxJ : ¬∃ g : Fin 4 ↪ Fin B.order,∀ i j,i≠j→J.adj (g i) (g j)=true := by
    rintro ⟨g,edges⟩
    exact C13Order47TriangleElevenCoreCheck.avoidsFour tri ⟨g.trans toG,edges⟩
  let f (i : Fin 3) : Fin B.order := Classical.choose (onto (r i))
  have physical (i : Fin 3) : toF (f i)=r i := Classical.choose_spec (onto (r i))
  let clique : Fin 3 ↪ Fin B.order := ⟨f,fun i j eq=>distinct
    ((physical i).symm.trans ((congrArg toF eq).trans (physical j)))⟩
  have all (i j : Fin 3) (ne : i≠j) : J.adj (clique i) (clique j)=true := by
    have options : ∀ i j : Fin 3, i≠j →
        j.val=(i.val+1)%3 ∨ i.val=(j.val+1)%3 := by decide +kernel
    change F.adj (toF (f i)) (toF (f j))=true
    rw [physical i,physical j]
    exact (options i j ne).elim (links i j) (fun edge=>(F.symm _ _).trans (links j i edge))
  have noSeven : ¬∃ g : Fin 7 ↪ Fin B.order,∀ i j,i≠j→J.adj (g i) (g j)=true := by
    rintro ⟨g,edges⟩
    let take : Fin 4 ↪ Fin 7 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact maxJ ⟨take.trans g,fun i j ne=>edges _ _ (fun eq=>ne (take.injective eq))⟩
  obtain ⟨M,long⟩ := C13Order47TriangleElevenExteriorReturn.recruit J order eJ conn avoidJ clique all maxJ noSeven
  let T' : Triangular J := ⟨0,clique,all,maxJ,M,long⟩
  exact C13Order47TriangleElevenSecondReturn.excludes T' rfl order eJ avoidJ

#print axioms excludes
end Erdos556External.C13Order47TriangleElevenComplete
