module
public meta import Lean.PrivateName
import all C13SixTwelveRim
import all C13FiniteEmbeddingFill

/-! Christian Hissibini, private. Two neighbors of a dense set of six
allow an exterior vertex to be inserted into a path on all six vertices. -/
namespace Erdos556External.C13SixRichBridge

open RamseyC12 C13PathsOnDisjointSets
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def words : Fin 9 → Fin 7 → Fin 7 :=
  ![![0,6,1,2,3,4,5],![0,6,1,3,5,2,4],![2,0,6,1,4,3,5],![3,0,6,1,5,4,2],![3,2,5,0,6,1,4],![3,4,0,6,1,2,5],![4,0,6,1,2,3,5],![2,0,6,1,3,5,4],![2,3,4,0,6,1,5]]

private def old (i : Fin 7) : Fin 6 := ⟨i.val%6,by omega⟩

private def pair (x y : Fin 6) : Fin 6 × Fin 6 :=
  if x.val<y.val then (x,y) else (y,x)

private def codes (i : Fin 15) : Fin 6 × Fin 6 :=
  (RamseyC9.edgePairs 6).get ⟨i.val,i.isLt⟩

private def left (i : Fin 9) (j : Fin 6) : Fin 7 := words i j.castSucc
private def right (i : Fin 9) (j : Fin 6) : Fin 7 := words i j.succ

private theorem distinct : ∀ i,Function.Injective (words i) := by decide +kernel
private theorem endpoints : ∀ i,words i 0≠6 ∧ words i 6≠6 := by decide +kernel
private theorem oldDistinct : ∀ i j,left i j≠6 → right i j≠6 → old (left i j)≠old (right i j) := by decide +kernel

private theorem attachment : ∀ i j,
    (left i j=6 → old (right i j)=0 ∨ old (right i j)=1) ∧
    (right i j=6 → old (left i j)=0 ∨ old (left i j)=1) := by decide +kernel

private theorem covered : ∀ a b c : Fin 15,∃ i,∀ j,
    left i j≠6 → right i j≠6→
    pair (old (left i j)) (old (right i j))≠codes a ∧
    pair (old (left i j)) (old (right i j))≠codes b ∧
    pair (old (left i j)) (old (right i j))≠codes c := by decide +kernel

macro "richCoverThree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixTwelveRim
    `Erdos556External.C13SixTwelveRim.cover_three))

private theorem find_word (F : Graph 6) (many : 12≤F.edgeCount) :
    ∃ i,∀ j,left i j≠6 → right i j≠6→F.adj (old (left i j)) (old (right i j))=true := by
  classical
  let U := (RamseyC9.edgePairs 6).toFinset
  let D := U.filter (fun p=>¬F.adj p.1 p.2=true)
  have count : U.card=15 := by decide +kernel
  have member (x y : Fin 6) (ne : x≠y) : pair x y∈U := by
    have check : ∀ x y : Fin 6,x≠y→pair x y∈(RamseyC9.edgePairs 6).toFinset := by decide +kernel
    exact check x y ne
  have edges : F.edgeCount=(U.filter (fun p=>F.adj p.1 p.2=true)).card := by
    change ((RamseyC9.edgePairs 6).filter (fun ij=>F.adj ij.1 ij.2)).length=_
    have nodup : (RamseyC9.edgePairs 6).Nodup := by decide +kernel
    rw [←List.toFinset_card_of_nodup (nodup.filter _),List.toFinset_filter]
  have split := Finset.card_filter_add_card_filter_not (s:=U) (fun p=>F.adj p.1 p.2=true)
  change (U.filter (fun p=>F.adj p.1 p.2=true)).card+D.card=U.card at split
  have small : D.card≤3 := by omega
  let bad := (Finset.univ : Finset (Fin 15)).filter (fun i=>codes i∈D)
  have oneToOne : Function.Injective codes := by decide +kernel
  let emb : Fin 15 ↪ Fin 6 × Fin 6 := ⟨codes,oneToOne⟩
  have image : bad.map emb = D := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      have exhaust : ∀ z : Fin 6 × Fin 6,z∈(RamseyC9.edgePairs 6).toFinset→∃ i,codes i=z := by decide +kernel
      obtain ⟨i,eq⟩ := exhaust p (Finset.mem_filter.mp hp).1
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hp⟩,eq⟩
  have less : bad.card≤3 := by
    rw [←image,Finset.card_map] at small
    exact small
  obtain ⟨a,b,c,sub⟩ := (richCoverThree%) bad less
  obtain ⟨i,safe⟩ := covered a b c
  refine ⟨i,?_⟩
  intro j lj rj
  let x := old (left i j)
  let y := old (right i j)
  have ne := oldDistinct i j lj rj
  have alive : F.adj (pair x y).1 (pair x y).2=true := by
    by_contra missing
    have inD : pair x y∈D := Finset.mem_filter.mpr ⟨member x y ne,missing⟩
    rw [←image] at inD
    obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp inD
    have known := sub hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at known
    obtain ⟨na,nb,nc⟩ := safe j lj rj
    change codes k=pair x y at eq
    exact known.elim (fun h=>na (eq.symm.trans (congrArg codes h))) (fun h=>
      h.elim (fun w=>nb (eq.symm.trans (congrArg codes w))) (fun w=>nc (eq.symm.trans (congrArg codes w))))
  unfold pair at alive
  split at alive
  · exact alive
  exact (F.symm _ _).trans alive

theorem insert_between {n : Nat} (G : Graph n) (S : Finset (Fin n)) (size : S.card=6)
    (many : 12≤G.edgeCountIn S.toList) {a b z : Fin n} (ha : a∈S) (hb : b∈S)
    (ne : a≠b) (hz : z∉S) (za : G.adj z a=true) (zb : G.adj z b=true) :
    ∃ u∈S,∃ v∈S,Nonempty (On (relation G) 6 u v (↑(insert z S) : Set (Fin n))) := by
  classical
  let firstTwo : Fin 2 ↪ ↥S := ⟨fun i=>if i=0 then ⟨a,ha⟩ else ⟨b,hb⟩,by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      exact ne (by simpa using congrArg Subtype.val eq)
    · exfalso
      exact ne (by simpa using (congrArg Subtype.val eq).symm)
    · rfl⟩
  obtain ⟨e,ordered⟩ := C13FiniteEmbeddingFill.extend ((Fintype.card_coe S).trans size) (by decide : 2≤6) firstTwo
  let tag : Fin 6 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have tagA : tag 0=a := congrArg (fun v : ↥S=>v.val) (ordered 0)
  have tagB : tag 1=b := congrArg (fun v : ↥S=>v.val) (ordered 1)
  let F := G.induced tag tag.injective
  have within (i : Fin 6) : tag i∈S := (e i).property
  have full : Function.Surjective e := by
    have key := Fintype.bijective_iff_injective_and_card (f:=e)
    rw [Fintype.card_fin,(Fintype.card_coe S).trans size] at key
    exact (key.mpr ⟨e.injective,rfl⟩).2
  have order : ((List.finRange 6).map tag).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) S.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    refine ⟨fun ⟨i,eq⟩=>eq ▸ within i,fun h=>?_⟩
    obtain ⟨i,eq⟩ := full ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  have money := G.edgeCountIn_induced tag tag.injective (List.finRange 6)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at money
  obtain ⟨i,safe⟩ := find_word F (by exact money.symm ▸ many)
  let lift (k : Fin 7) := if k=6 then z else tag (old k)
  have liftInj : Function.Injective lift := by
    intro j k eq
    by_cases hj : j=6 <;> by_cases hk : k=6
    · exact hj.trans hk.symm
    · exfalso
      have conflict : z=tag (old k) := by simpa only [lift,if_pos hj,if_neg hk] using eq
      exact hz (conflict.symm ▸ within (old k))
    · exfalso
      have conflict : tag (old j)=z := by simpa only [lift,if_neg hj,if_pos hk] using eq
      exact hz (conflict ▸ within (old j))
    have same : tag (old j)=tag (old k) := by simpa [lift,hj,hk] using eq
    have oldInj : ∀ x y : Fin 7,x≠6→y≠6 → old x=old y→x=y := by decide +kernel
    exact oldInj j k hj hk (tag.injective same)
  have edges (j : Fin 6) : G.adj (lift (left i j)) (lift (right i j))=true := by
    by_cases hL : left i j=6
    · have hR : right i j≠6 := by
        intro eq
        have same := distinct i (hL.trans eq.symm)
        have values := congrArg Fin.val same
        simp at values
      have link := (attachment i j).1 hL
      rcases link with la|lb
      · simpa [lift,hL,hR,la,tagA] using za
      · simpa [lift,hL,hR,lb,tagB] using zb
    by_cases hR : right i j=6
    · rw [G.symm]
      have link := (attachment i j).2 hR
      rcases link with la|lb
      · simpa [lift,hL,hR,la,tagA] using za
      · simpa [lift,hL,hR,lb,tagB] using zb
    have adj : G.adj (tag (old (left i j))) (tag (old (right i j)))=true := safe j hL hR
    simpa [lift,hL,hR] using adj
  let v := lift ∘ words i
  have endpoint (j : Fin 7) (h : words i j≠6) : v j∈S := by
    simpa [v,lift,h] using within (old (words i j))
  refine ⟨v 0,endpoint 0 (endpoints i).1,v 6,endpoint 6 (endpoints i).2,⟨⟨
    ⟨v,liftInj.comp (distinct i),rfl,rfl,edges⟩,?_⟩⟩⟩
  intro k
  by_cases h : words i k=6 <;> simp [v,lift,h,within]

#print axioms insert_between
end Erdos556External.C13SixRichBridge

