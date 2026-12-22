module
import all C13BipartiteDefects

/-! Christian Hissibini, private. Count missing rows, missing columns,
and a disjoint missing rectangle in one actual bipartite cut. -/
namespace Erdos556External.C13DefectPacking

open RamseyC9 C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private noncomputable def missingPairs {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (A ×ˢ B).filter (fun p=>¬G.Adj p.1 p.2)

private theorem pair_spec {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y : Fin n} :
    (x,y)∈missingPairs G A B ↔ x∈A ∧ y∈B ∧ ¬G.Adj x y := by
  classical
  simp [missingPairs,and_assoc]

private theorem count_rows {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (A : Finset (Fin n)) :
    (missingPairs G A (side part (!c))).card = ∑ x∈A,(defects G part c x).card := by
  classical
  unfold missingPairs
  simp only [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_filter]
  rfl

private theorem count_columns {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (B : Finset (Fin n)) :
    (missingPairs G (side part c) B).card = ∑ y∈B,(defects G part (!c) y).card := by
  classical
  unfold missingPairs
  simp only [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.sum_filter]
  have agree : ((side part c).filter (fun x=>¬G.Adj x y))=defects G part (!c) y := by
    ext x
    rw [Finset.mem_filter,defects_spec,Bool.not_not]
    exact and_congr_right (fun _=>not_congr ⟨G.symmetric,G.symmetric⟩)
  rw [agree]

theorem pays {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool)
    (A B X Y : Finset (Fin n)) (inA : A⊆side part c) (inB : B⊆side part (!c))
    (inX : X⊆side part c) (inY : Y⊆side part (!c))
    (apartA : Disjoint A X) (apartB : Disjoint B Y)
    (missing : ∀ x∈X,∀ y∈Y,¬G.Adj x y) :
    G.edgeCount+(∑ x∈A,(defects G part c x).card)+(∑ y∈B,(defects G part (!c) y).card)+X.card*Y.card≤
      (side part c).card*(side part (!c)).card+A.card*B.card := by
  classical
  let R := missingPairs G A (side part (!c))
  let C := missingPairs G (side part c) B
  let XY := X ×ˢ Y
  let D := missingPairs G (side part c) (side part (!c))
  have disjoint : Disjoint (R∪C) XY := Finset.disjoint_left.mpr (by
    rintro ⟨x,y⟩ hx hy
    obtain ⟨xHigh,yHigh⟩ := Finset.mem_product.mp hy
    rcases Finset.mem_union.mp hx with row | column
    · exact (Finset.disjoint_left.mp apartA) (pair_spec.mp row).1 xHigh
    exact (Finset.disjoint_left.mp apartB) (pair_spec.mp column).2.1 yHigh)
  have all : (R∪C)∪XY⊆D := by
    rintro ⟨x,y⟩ has
    apply pair_spec.mpr
    rcases Finset.mem_union.mp has with counted | high
    · rcases Finset.mem_union.mp counted with row | column
      · obtain ⟨hx,hy,miss⟩ := pair_spec.mp row
        exact ⟨inA hx,hy,miss⟩
      obtain ⟨hx,hy,miss⟩ := pair_spec.mp column
      exact ⟨hx,inB hy,miss⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp high
    exact ⟨inX hx,inY hy,missing x hx y hy⟩
  have shared : R∩C⊆A ×ˢ B := by
    rintro ⟨x,y⟩ both
    obtain ⟨row,column⟩ := Finset.mem_inter.mp both
    exact Finset.mem_product.mpr ⟨(pair_spec.mp row).1,(pair_spec.mp column).2.1⟩
  have normal := Finset.card_union_add_card_inter R C
  have subsetCard := Finset.card_le_card all
  rw [Finset.card_union_of_disjoint disjoint] at subsetCard
  have sharedCard := Finset.card_le_card shared
  rw [Finset.card_product] at sharedCard
  have rCount : R.card=∑ x∈A,(defects G part c x).card := count_rows G part c A
  have cCount : C.card=∑ y∈B,(defects G part (!c) y).card := count_columns G part c B
  have xyCount : XY.card=X.card*Y.card := Finset.card_product X Y
  have dCount : D.card=∑ x∈side part c,(defects G part c x).card := count_rows G part c _
  have eq := oriented G part proper c
  rw [rCount,cCount] at normal
  rw [xyCount,dCount] at subsetCard
  omega

#print axioms pays

end Erdos556External.C13DefectPacking
