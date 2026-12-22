module
import all Erdos556External.SeparatorPathCompression

/-! Christian Hissibini, private. Two real Menger links between the
first two parts of a separator. Shortening through the third part
retains endpoint labels, terminal cleanliness and disjoint interiors. -/
namespace Erdos556External.ThirdComponentLinks

open SimpleGraph Erdos556.OddWindows SeparatorPathCompression
set_option autoImplicit false
open scoped Classical
universe u

structure Links {V : Type u} (G : SimpleGraph V) (A B X : Finset V) where
  left : Fin 2 → V
  right : Fin 2 → V
  distinctLeft : Function.Injective left
  distinctRight : Function.Injective right
  length : Fin 2 → Nat
  paths : ∀ i,Path G.Adj (length i+1)
  terminals : ∀ i,left i∈A ∧ right i∈B ∧
    (paths i).vertex ⟨0,by omega⟩=left i ∧ (paths i).vertex ⟨length i,by omega⟩=right i
  cleanLeft : ∀ i j,(paths i).vertex j∈A → (paths i).vertex j=left i
  cleanRight : ∀ i j,(paths i).vertex j∈B → (paths i).vertex j=right i
  separated : ∀ i j,i≠j → ∀ s t,(paths i).vertex s≠(paths j).vertex t
  minLength : ∀ i,2≤length i
  totalLength : length 0+length 1≤X.card+8

private def interior {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) (i : Fin (q-1)) : V :=
  P.vertex ⟨i.val+1,by have bound:=i.isLt;omega⟩

private theorem interior_injective {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) : Function.Injective (interior P) := by
  intro i j same
  have eq := congrArg Fin.val (P.injective same)
  change i.val+1=j.val+1 at eq
  exact Fin.ext (by omega)

theorem recruit {V : Type u} [Finite V] (G : SimpleGraph V) (A B C X : Finset V)
    (clean : ∀ x∈A,x∉B ∧ x∉C) (other : ∀ y∈B,y∉C)
    (cover : ∀ x,x∈A ∨ x∈B ∨ x∈C ∨ x∈X)
    (noEdge : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (largeA : 2≤A.card) (largeB : 2≤B.card)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected)
    (d : Nat) (minimum : ∀ x∈C,d≤(C.filter (G.Adj x)).card)
    (dense : C.card+5≤2*d) : Nonempty (Links G A B X) := by
  classical
  obtain ⟨a,b,onceA,onceB,oldLength,old,valid,apart⟩ :=
    RoutePathTransport.recruit_indexed G 2 connected A B largeA largeB
  have common (x : V) (hx : x∈C) (y : V) (hy : y∈C) (_ : x≠y)
      (reserved : Finset V) (few : reserved.card≤3) :
      ∃ w∈C,w∉reserved ∧ G.Adj x w ∧ G.Adj w y :=
    common_from_degree G C d minimum dense x hx y hy reserved few
  obtain ⟨T⟩ := two_paths (old 0) (old 1) C (apart 0 1 (by decide))
    (fun _ edge=>G.irrefl edge) common
  let length : Fin 2 → Nat := fun i=>if i.val=0 then T.a else T.b
  let paths (i : Fin 2) : Path G.Adj (length i+1) :=
    if h : i.val=0 then (by simpa only [length,if_pos h] using T.first)
    else (by simpa only [length,if_neg h] using T.second)
  have either (i : Fin 2) : i=0 ∨ i=1 := by
    have fit := i.isLt
    by_cases zero : i.val=0
    · exact Or.inl (Fin.ext zero)
    exact Or.inr (Fin.ext (by omega))
  have info (i : Fin 2) :
      a i∈A ∧ b i∈B ∧ (paths i).vertex ⟨0,by omega⟩=a i ∧
        (paths i).vertex ⟨length i,by omega⟩=b i := by
    have oldA := (valid i).1
    have oldB := (valid i).2.1
    refine ⟨oldA,oldB,?_⟩
    rcases either i with rfl | rfl
    · exact ⟨T.firstStarts.trans (valid 0).2.2.1,T.firstEnds.trans (valid 0).2.2.2.1⟩
    exact ⟨T.secondStarts.trans (valid 1).2.2.1,T.secondEnds.trans (valid 1).2.2.2.1⟩
  have survives {i : Fin 2} (j : Fin (length i+1)) (away : (paths i).vertex j∉C) :
      ∃ k,(paths i).vertex j=(old i).vertex k := by
    rcases either i with rfl | rfl
    · exact T.firstOutside j away
    exact T.secondOutside j away
  have cleanA (i : Fin 2) (j : Fin (length i+1)) (member : (paths i).vertex j∈A) :
      (paths i).vertex j=a i := by
    obtain ⟨k,same⟩ := survives j (clean _ member).2
    rw [same] at member ⊢
    exact (valid i).2.2.2.2.1 k member
  have cleanB (i : Fin 2) (j : Fin (length i+1)) (member : (paths i).vertex j∈B) :
      (paths i).vertex j=b i := by
    obtain ⟨k,same⟩ := survives j (other _ member)
    rw [same] at member ⊢
    exact (valid i).2.2.2.2.2 k member
  have separate (i j : Fin 2) (different : i≠j)
      (u : Fin (length i+1)) (v : Fin (length j+1)) :
      (paths i).vertex u≠(paths j).vertex v := by
    rcases either i with rfl | rfl <;> rcases either j with rfl | rfl
    · exact False.elim (different rfl)
    · exact T.disjoint u v
    · exact (T.disjoint v u).symm
    exact False.elim (different rfl)
  have long (i : Fin 2) : 2≤length i := by
    have p := info i
    by_contra! short
    have samples : length i=0 ∨ length i=1 := by omega
    rcases samples with zero | one
    · have endIndex : (⟨length i,by omega⟩ : Fin (length i+1))=⟨0,by omega⟩ := Fin.ext zero
      have equal : a i=b i := p.2.2.1.symm.trans ((congrArg (paths i).vertex endIndex).symm.trans p.2.2.2)
      exact (clean (a i) p.1).1 (by rw [equal];exact p.2.1)
    have step := (paths i).step ⟨0,by omega⟩
    change G.Adj ((paths i).vertex ⟨0,by omega⟩) ((paths i).vertex ⟨1,by omega⟩) at step
    have endIndex : (⟨1,by omega⟩ : Fin (length i+1))=⟨length i,by omega⟩ := Fin.ext one.symm
    rw [endIndex,p.2.2.1,p.2.2.2] at step
    exact noEdge _ p.1 _ p.2.1 step
  have within (i : Fin 2) (k : Fin (length i-1)) :
      interior (paths i) k∈X∪T.stock := by
    let j : Fin (length i+1) := ⟨k.val+1,by have h:=k.isLt;omega⟩
    have excludedA : (paths i).vertex j∉A := by
      intro member
      have eq := congrArg Fin.val ((paths i).injective ((cleanA i j member).trans (info i).2.2.1.symm))
      dsimp only [j] at eq
      omega
    have excludedB : (paths i).vertex j∉B := by
      intro member
      have eq := congrArg Fin.val ((paths i).injective ((cleanB i j member).trans (info i).2.2.2.symm))
      dsimp only [j] at eq
      have room := k.isLt
      omega
    rcases cover ((paths i).vertex j) with atA | atB | atC | inCut
    · exact False.elim (excludedA atA)
    · exact False.elim (excludedB atB)
    · change (paths i).vertex j∈X∪T.stock
      apply Finset.mem_union_right
      rcases either i with rfl | rfl
      · exact T.firstIn j atC
      exact T.secondIn j atC
    exact Finset.mem_union_left _ inCut
  let interiorSet (i : Fin 2) := Finset.univ.image (interior (paths i))
  have count (i : Fin 2) : (interiorSet i).card=length i-1 := by
    simp only [interiorSet,Finset.card_image_of_injective _ (interior_injective _),
      Finset.card_univ,Fintype.card_fin]
  have disjointSets : Disjoint (interiorSet 0) (interiorSet 1) := by
    apply Finset.disjoint_left.mpr
    intro v h j
    obtain ⟨u,_,same⟩ := Finset.mem_image.mp h
    obtain ⟨w,_,other⟩ := Finset.mem_image.mp j
    exact separate 0 1 (by decide) _ _ (same.trans other.symm)
  have total := Finset.card_union_of_disjoint disjointSets
  rw [count,count] at total
  have ceiling : ((interiorSet 0)∪(interiorSet 1)).card≤(X∪T.stock).card := by
    apply Finset.card_le_card
    intro x member
    rcases Finset.mem_union.mp member with left | right
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp left
      exact within 0 k
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp right
    exact within 1 k
  have budget := Finset.card_union_le X T.stock
  have few := T.few
  have low0 := long 0
  have low1 := long 1
  exact ⟨⟨a,b,onceA,onceB,length,paths,info,cleanA,cleanB,separate,long,by omega⟩⟩

#print axioms recruit

end Erdos556External.ThirdComponentLinks
