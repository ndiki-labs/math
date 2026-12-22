module
import all Erdos556External.ActualExteriorBlock26
import all Erdos556External.RootedThreePaths26
import all Erdos556External.ThreeSegmentBlock26

/-! Private selected composite threshold116 graph root. Christian Hissibini.
Recruit the actual high exterior and its induced labelled dense block,
every prescribed-endpoint block path, and all physical25linkages. Nothing
except the stated true graph/path hypotheses is supplied to this root.
Size-one/two components remain for the separate successor edge-count proof.
DRAFT until independent all-new-constant replay and native admission. -/
namespace Erdos556External.ActualExteriorComponents26
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

theorem components_le_two {V : Type u} [Fintype V] {p δ b m : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : Fintype.card V+4*b≤4*δ+15) (bLong : 20≤b)
    (order : 4*m≤Fintype.card V+6) (pCap : p≤2*m+1) (mCap : m≤6*b+4)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 61≤p)
    (contactMargin : p+106≤4*δ) (absent : ¬Extends P) :
    ∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2 := by
  classical
  rcases ActualExteriorBlock26.recruit G minimum P contactMargin absent with present|small
  · obtain ⟨D⟩:=present
    let labels : Fin D.order → V:=fun i=>(D.labels i).val
    have injective : Function.Injective labels := by
      intro i j same
      exact D.injective (Subtype.ext same)
    let B : Finset V:=Finset.univ.image labels
    have size : B.card=D.order := by
      simp only [B,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
    have outside : ∀ k,P.vertex k∉B := by
      intro k member
      obtain ⟨i,_,same⟩:=Finset.mem_image.mp member
      exact (D.labels i).property k same.symm
    have rooted : ∀ x∈B,∀ y∈B,x≠y →
        ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
          Q.vertex ⟨0,by omega⟩=x ∧ Q.vertex ⟨q,by omega⟩=y ∧ ∀ t,Q.vertex t∈B := by
      intro x hx y hy different
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
      have indices : i≠j:=fun same=>different (congrArg labels same)
      obtain ⟨q,long,Q,first,last⟩:=RootedThreePaths26.rooted_in_dense_block D.large
        D.graph D.connected D.dense i j indices
      let R : Path G.Adj (q+1):={
        vertex:=labels ∘ Q.vertex
        injective:=injective.comp Q.injective
        step:=fun t=>(D.edges _ _).mp (Q.step t) }
      refine ⟨q,long,R,congrArg labels first,congrArg labels last,?_⟩
      intro t
      exact Finset.mem_image.mpr ⟨Q.vertex t,Finset.mem_univ _,rfl⟩
    have blockSize : 25≤B.card:=by rw [size];have large:=D.large;omega
    exact False.elim (absent (ThreeSegmentBlock26.extend_from_block G minimum margin bLong
      order pCap mCap connected P pLong B blockSize outside rooted))
  · exact small

#check components_le_two
#print axioms components_le_two
end Erdos556External.ActualExteriorComponents26
