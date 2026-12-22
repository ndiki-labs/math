module
import all Erdos556External.ThreeSegmentRoute
import all Erdos556External.RoutePathTransport
import all Erdos556External.CompatibleExteriorRoute
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort

/-! Private candidate, Christian Hissibini. r85 threshold116, actual
linkage from the reference triangle AFTER deletion of its third vertex.
Recruit25 physical routes, choose nine departures in one position block,
join to a rooted exterior-block path, then reuse existing growth. The
actual block and its rooted-path property remain explicit upstream
premises. DRAFT until kernel replay/type/axioms/admission. -/
namespace Erdos556External.ThreeSegmentBlock26
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped BigOperators Classical
universe u
set_option autoImplicit false

private theorem fiber_nine (code : Fin 25 → Fin 3) :
    ∃ h : Fin 3, 9 ≤ Fintype.card {i : Fin 25 // code i=h} := by
  classical
  let e : (Σ h : Fin 3, {i : Fin 25 // code i=h}) ≃ Fin 25 := {
    toFun:=fun a=>a.2.val
    invFun:=fun i=>⟨code i,⟨i,rfl⟩⟩
    left_inv:=by
      intro a
      rcases a with ⟨h,⟨i,same⟩⟩
      cases same
      rfl
    right_inv:=by intro i;rfl }
  have total:=Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_fin] at total
  by_contra absent
  have small (h : Fin 3) : Fintype.card {i : Fin 25 // code i=h} ≤ 8 := by
    by_contra big
    exact absent ⟨h,by omega⟩
  have bound:=Finset.sum_le_sum (fun h (_ : h∈(Finset.univ : Finset (Fin 3)))=>small h)
  have cap : (∑ h : Fin 3,8)=24 := by decide
  rw [cap] at bound
  omega

private theorem select_departures {p : Nat} (f : Fin 25 → Fin (p+1))
    (injective : Function.Injective f) :
    ∃ i j : Fin 25, (f i).val+8≤(f j).val ∧ 3*((f j).val-(f i).val)≤p := by
  classical
  let D:=p/3+1
  have positive : 0<D := by dsimp only [D];omega
  have cover : p<3*D := by
    have:=Nat.mod_add_div p 3
    have:=Nat.mod_lt p (by omega : 0<3)
    dsimp only [D]
    omega
  let code : Fin 25 → Fin 3:=fun i=>⟨(f i).val/D,
    (Nat.div_lt_iff_lt_mul positive).2 (by have:=(f i).isLt;omega)⟩
  obtain ⟨h,large⟩:=fiber_nine code
  obtain ⟨embedding⟩ : Nonempty (Fin 9 ↪ {i : Fin 25 // code i=h}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using large)
  let chosen : Fin 9 → Fin (p+1):=fun r=>f (embedding r).val
  have chosenInj : Function.Injective chosen := by
    intro r s same
    apply embedding.injective
    exact Subtype.ext (injective same)
  let L:List (Fin (p+1)):=(List.ofFn chosen).insertionSort (·≤·)
  have permutation : L.Perm (List.ofFn chosen):=List.perm_insertionSort (·≤·) _
  have size : L.length=9 := by simp only [L,List.length_insertionSort,List.length_ofFn]
  have nd : L.Nodup:=permutation.nodup_iff.mpr (List.nodup_ofFn.mpr chosenInj)
  have sorted : L.SortedLT:=((List.pairwise_insertionSort (·≤·) (List.ofFn chosen)).sortedLE).sortedLT_of_nodup nd
  let e : Fin 9 → Fin (p+1):=fun r=>L.get ⟨r.val,by rw [size];exact r.isLt⟩
  have increasing : StrictMono e := by
    intro r s less
    exact sorted.strictMono_get (show (⟨r.val,by rw [size];exact r.isLt⟩ : Fin L.length)<⟨s.val,by rw [size];exact s.isLt⟩ from less)
  have comesFrom (r : Fin 9) : ∃ t : Fin 9, chosen t=e r := by
    exact List.mem_ofFn.mp (permutation.mem_iff.mp (List.get_mem L _))
  let route : Fin 9 → Fin 25:=fun r=>(embedding (Classical.choose (comesFrom r))).val
  have realizes (r : Fin 9) : f (route r)=e r:=Classical.choose_spec (comesFrom r)
  have ordered : StrictMono (fun r : Fin 9=>(f (route r)).val) := by
    intro r s less
    change (f (route r)).val < (f (route s)).val
    rw [realizes,realizes]
    exact increasing less
  have c0:=ordered (by decide : (0:Fin 9)<1)
  have c1:=ordered (by decide : (1:Fin 9)<2)
  have c2:=ordered (by decide : (2:Fin 9)<3)
  have c3:=ordered (by decide : (3:Fin 9)<4)
  have c4:=ordered (by decide : (4:Fin 9)<5)
  have c5:=ordered (by decide : (5:Fin 9)<6)
  have c6:=ordered (by decide : (6:Fin 9)<7)
  have c7:=ordered (by decide : (7:Fin 9)<8)
  dsimp only at c0 c1 c2 c3 c4 c5 c6 c7
  have separated : (f (route 0)).val+8≤(f (route 8)).val := by omega
  have sameBlock (r : Fin 9) : code (route r)=h :=
    (embedding (Classical.choose (comesFrom r))).property
  have qa:=congrArg Fin.val (sameBlock 0)
  have qb:=congrArg Fin.val (sameBlock 8)
  change (f (route 0)).val/D=h.val at qa
  change (f (route 8)).val/D=h.val at qb
  have da:=Nat.mod_add_div (f (route 0)).val D
  have db:=Nat.mod_add_div (f (route 8)).val D
  have ra:=Nat.mod_lt (f (route 0)).val positive
  have rb:=Nat.mod_lt (f (route 8)).val positive
  rw [qa] at da
  rw [qb] at db
  have width : (f (route 8)).val-(f (route 0)).val≤p/3 := by
    dsimp only [D] at da db ra rb
    omega
  exact ⟨route 0,route 8,separated,(Nat.mul_le_mul_left 3 width).trans
    (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self p 3)⟩

/-- Physical linkage is recruited from deletion-connectivity. The block's
rooted paths are an explicit upstream graph premise, not a supplied return. -/
theorem extend_from_block {V : Type u} [Fintype V] {p δ b m : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : Fintype.card V+4*b≤4*δ+15) (bLong : 20≤b)
    (order : 4*m≤Fintype.card V+6) (pCap : p≤2*m+1) (mCap : m≤6*b+4)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 61≤p)
    (B : Finset V) (blockSize : 25≤B.card)
    (outside : ∀ i,P.vertex i∉B)
    (rooted : ∀ x∈B,∀ y∈B,x≠y →
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        Q.vertex ⟨0,by omega⟩=x ∧ Q.vertex ⟨q,by omega⟩=y ∧ ∀ t,Q.vertex t∈B) :
    Extends P := by
  classical
  let A : Finset V:=Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed G 25 connected A B (by omega) blockSize
  have onP (r : Fin 25) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin 25 → Fin (p+1):=fun r=>Classical.choose (onP r)
  have realizes (r : Fin 25) : P.vertex (f r)=a r:=Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,separated,close⟩:=select_departures f injF
  have different : i≠j := by intro same;subst j;omega
  obtain ⟨q,long,Q,first,last,inside⟩:=rooted (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  have apart : ∀ i j,P.vertex i≠Q.vertex j := by
    intro i j same
    apply outside i
    rw [same]
    exact inside j
  have start (r : Fin 25) : (paths r).vertex ⟨0,by omega⟩=P.vertex (f r) :=
    (valid r).2.2.1.trans (realizes r).symm
  have cleanP (r : Fin 25) : ∀ t s,(paths r).vertex t=P.vertex s →
      (paths r).vertex t=P.vertex (f r) := by
    intro t s same
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanQA : ∀ t s,(paths i).vertex t=Q.vertex s → (paths i).vertex t=Q.vertex ⟨0,by omega⟩ := by
    intro t s same
    have member : (paths i).vertex t∈B := by rw [same];exact inside s
    exact ((valid i).2.2.2.2.2 t member).trans first.symm
  have cleanQB : ∀ t s,(paths j).vertex t=Q.vertex s → (paths j).vertex t=Q.vertex ⟨q,by omega⟩ := by
    intro t s same
    have member : (paths j).vertex t∈B := by rw [same];exact inside s
    exact ((valid j).2.2.2.2.2 t member).trans last.symm
  obtain ⟨n,longR,R,rapart,enter,leave⟩:=CompatibleExteriorRoute.from_two_routes
    (fun _ _ e=>e.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) (start i) ((valid i).2.2.2.1.trans first.symm)
    (start j) ((valid j).2.2.2.1.trans last.symm) (cleanP i) (cleanP j)
    cleanQA cleanQB (disjoint i j different) (Or.inl (by simpa using long))
  exact ThreeSegmentRoute.extend_from_any_exterior_route G minimum margin bLong order pCap mCap
    P R rapart (f i) (f j) pLong longR separated close enter leave

#check extend_from_block
#print axioms extend_from_block
end Erdos556External.ThreeSegmentBlock26
